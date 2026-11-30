-- Prove2me | Theorems.hex_5a.hex_c2.Thm_CentralStrQ_Supplement_lemma_7_1
-- name    : CentralStrQ.Supplement.lemma_7_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:46.074443+00:00
-- url     : https://prove2.me/theorems/5ac28042-437c-5422-ae9d-8356848b4e9e
-- title:
--   Lemma 7.1 — prefix extension access via BWT queries on $\mathrm{seq\text{-}to\text{-}str}_\sigma(W)$
-- statement:
--   Let $\sigma\in\mathbb Z_{\ge 2}$ and let $W[1\,.\,.\,m]$ be a sequence of $m\ge\sigma$ strings of common length $\ell\ge 1$ over the alphabet $[0\,.\,.\,\sigma)$. Let $T=\mathrm{seq\text{-}to\text{-}str}_\sigma(W)\in[0\,.\,.\,2\sigma)^*$ be the sequence-to-string mapping of Definition 4.25,
--   $$T=\bigodot_{i=1}^{m}\Big(\overline{W[i]}\cdot c\cdot \mathrm{increase}_\sigma(\mathrm{map}_{m,\sigma}(i-1))\Big),\qquad c=\sigma,$$
--   where $\overline{Y}$ denotes the reversal of $Y$ and $\mathrm{map}_{m,\sigma}(t)$ is the $\lceil\log_\sigma m\rceil$-digit base-$\sigma$ representation of $t$.
--
--   For every nonempty $X\in[0\,.\,.\,\sigma)^+$ with $|X|<\ell$ and every $r\in[1\,.\,.\,m]$, let $b_X=\mathrm{RangeBeg}(\overline X\cdot c,T)$ and $e_X=\mathrm{RangeEnd}(\overline X\cdot c,T)$ (Definition 3.1: $\mathrm{RangeBeg}(P,T)$ is the number of suffixes of $T$ that are lexicographically smaller than $P$, and $\mathrm{RangeEnd}(P,T)=\mathrm{RangeBeg}(P,T)+|\mathrm{Occ}(P,T)|$). Then
--   $$\text{prefix-extension-access}_W(r,X)=\begin{cases}\mathrm{BWT}_T[b_X+r] & \text{if } b_X+r\le e_X,\\ +\infty&\text{otherwise.}\end{cases}$$
--
--   Here $\text{prefix-extension-access}_W(r,X)=W[j][|X|+1]$ for $j=\text{prefix-select}_W(r,X)$, the $r$-th smallest index $j$ such that $X$ is a prefix of $W[j]$ (and $+\infty$ if there is no such index), and $\mathrm{BWT}_T[i]$ is the symbol preceding the suffix $T[\mathrm{SA}_T[i]\,.\,.\,|T|]$ in the cyclic string $T$ (Definition 3.15).
--
--   **Formalization Note.** Strings are lists of natural numbers with 1-based positions; $W$ is `IsSeq σ m ℓ W`; $+\infty$ is `none`. The overlines (reversals), which the text layer of the manuscript drops, are restored as on the rendered page. $\mathrm{RangeEnd}$ is written out via the occurrence set. All notions are the published platform definitions (`seqToStr`, `rangeBeg`, `factor`, `prefixExtAccess`, `BWT`).
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 7.1, pp.68–69 (PDF pp.69–70)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays
import Definitions.hex_ec.hex_d2.Def_CentralStrQ_Supplement_PrefixQueries
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile
import Definitions.hex_e1.hex_c6.Def_CentralStrQ_Supp_SeqToStr

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 7.1, pp.68–69 (PDF pp.69–70): "Let σ ∈ Z≥2, and let W[1..m] be a sequence of m ≥ σ strings of length ℓ ≥ 1 over alphabet [0..σ). Denote T = seq-to-strσ(W) ∈ [0..2σ)* (Definition 4.25), and denote c = σ. For every X ∈ [0..σ)+ satisfying |X| < ℓ and every r ∈ [1..m], denote bX = RangeBeg(X̄·c, T) and eX = RangeEnd(X̄·c, T) (Definitions 3.1 and 3.30). Then, it holds prefix-extension-accessW(r, X) = BWTT[bX + r] if bX + r ≤ eX, +∞ otherwise."

**Formalization Note.** Strings are `List ℕ` with 1-based positions; a sequence `W[1..m]` of `m` strings of length `ℓ` over `[0..σ)` is `IsSeq σ m ℓ W` (entry `i − 1` of the list is `W[i]`), `X ∈ [0..σ)^+` is `IsStr σ X ∧ X ≠ []`. `seq-to-str_σ` is the published `seqToStr` (Definition 4.25, with the reversal `rev(W[i])` that the text layer of the manuscript drops). The manuscript's text layer also drops the overlines of `X̄` (reversal) in the patterns `X̄·c`; they are restored here (`X.reverse ++ [c]`), as on the rendered page. `RangeBeg` is the published `rangeBeg`, and `RangeEnd(P, T) = RangeBeg(P, T) + |Occ(P, T)|` is written out with `Occ(P, T) = {j ∈ [1..|T|] : j + |P| ≤ |T| + 1, T[j..j+|P|) = P}` (Definition 3.1). `prefix-extension-access` is the published `prefixExtAccess` (Definition 3.30; `none` is `+∞`) and `BWT` the published BWT array (Definition 3.15). -/
theorem lemma_7_1 (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) (X : List ℕ) (hX : IsStr σ X) (hXne : X ≠ []) (hXℓ : X.length < ℓ)
    (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let T := seqToStr σ W
    let c := σ
    let P := X.reverse ++ [c]
    let bX := rangeBeg P T
    let eX := rangeBeg P T + ((Finset.Icc 1 T.length).filter fun j =>
      j + P.length ≤ T.length + 1 ∧ factor T j (j + P.length) = P).card
    prefixExtAccess W r X = if bX + r ≤ eX then some (BWT (seqToStr σ W) (bX + r)) else none := by sorry

end CentralStrQ.Supplement
