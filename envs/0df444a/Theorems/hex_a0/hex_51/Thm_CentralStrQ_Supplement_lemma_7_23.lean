-- Prove2me | Theorems.hex_a0.hex_51.Thm_CentralStrQ_Supplement_lemma_7_23
-- name    : CentralStrQ.Supplement.lemma_7_23
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:43.507332+00:00
-- url     : https://prove2.me/theorems/a051a146-8b1b-5d8d-9439-599858afbd02
-- title:
--   Lemma 7.23 — prefix extension mapping via LF queries on $\mathrm{seq\text{-}to\text{-}str}_\sigma(W)$
-- statement:
--   Let $\sigma\in\mathbb Z_{\ge 2}$ and let $W[1\,.\,.\,m]$ be a sequence of $m\ge\sigma$ strings of common length $\ell\ge 1$ over $[0\,.\,.\,\sigma)$. Let $T=\mathrm{seq\text{-}to\text{-}str}_\sigma(W)\in[0\,.\,.\,2\sigma)^*$ (Definition 4.25: $T=\bigodot_{i=1}^{m}\big(\overline{W[i]}\cdot c\cdot\mathrm{increase}_\sigma(\mathrm{map}_{m,\sigma}(i-1))\big)$ with $c=\sigma$ and $\overline{Y}$ the reversal of $Y$). For every nonempty $X\in[0\,.\,.\,\sigma)^+$ with $|X|<\ell$ and every $r\in[1\,.\,.\,m]$, let $b_X=\mathrm{RangeBeg}(\overline X\cdot c,T)$ and $e_X=\mathrm{RangeEnd}(\overline X\cdot c,T)$ (Definition 3.1).
--
--   * If $b_X+r>e_X$, then $\text{prefix-extension-mapping}_W(r,X)=+\infty$.
--   * Otherwise, let $q=\mathrm{LF}_T[b_X+r]$. There is a unique symbol $a\in[0\,.\,.\,\sigma)$ with $\mathrm{RangeBeg}(a,T)<q\le\mathrm{RangeEnd}(a,T)$, and
--   $$\text{prefix-extension-mapping}_W(r,X)=\big(a,\;q-\mathrm{RangeBeg}(\overline{X\cdot a}\cdot c,\,T)\big).$$
--
--   Here $\mathrm{RangeBeg}(P,T)$ counts the suffixes of $T$ smaller than $P$, $\mathrm{RangeEnd}(P,T)=\mathrm{RangeBeg}(P,T)+|\mathrm{Occ}(P,T)|$, $\mathrm{LF}_T[i]=\mathrm{SA}^{-1}_T[\mathrm{SA}_T[i]-1]$ if $\mathrm{SA}_T[i]>1$ and $\mathrm{SA}^{-1}_T[|T|]$ otherwise (Definition 3.16), and, with $j=\text{prefix-select}_W(r,X)$, $\text{prefix-extension-mapping}_W(r,X)=\big(W[j][|X|+1],\ \text{prefix-special-rank}_W(j,|X|+1)\big)$, or $+\infty$ if $j=\infty$ (Definition 3.30).
--
--   **Formalization Note.** $+\infty$ is `none`; the second coordinate is stated as an identity over $\mathbb Z$. The overlines (reversals), lost in the text layer of the manuscript, are restored as on the rendered page. The definitions are the published `seqToStr`, `rangeBeg`, `factor`, `LF`, `prefixExtMap`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 7.23, pp.104–105 (PDF pp.105–106)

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

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 7.23, pp.104–105 (PDF pp.105–106): "Let σ ∈ Z≥2, and let W[1..m] be a sequence of m ≥ σ strings of length ℓ ≥ 1 over alphabet [0..σ). Denote T = seq-to-strσ(W) ∈ [0..2σ)* (Definition 4.25), and denote c = σ. For every X ∈ [0..σ)+ satisfying |X| < ℓ and every r ∈ [1..m], denote bX = RangeBeg(X̄·c, T) and eX = RangeEnd(X̄·c, T) (Definition 3.1). If bX + r > eX, then it holds prefix-extension-mappingW(r, X) = +∞. Otherwise, it holds prefix-extension-mappingW(r, X) = (a, q − RangeBeg(overline(X·a)·c, T)), where q = LFT[bX + r] and a ∈ [0..σ) is the unique symbol satisfying RangeBeg(a, T) < q ≤ RangeEnd(a, T)."

**Formalization Note.** Strings are `List ℕ` with 1-based positions; a sequence `W[1..m]` of `m` strings of length `ℓ` over `[0..σ)` is `IsSeq σ m ℓ W` (entry `i − 1` of the list is `W[i]`), `X ∈ [0..σ)^+` is `IsStr σ X ∧ X ≠ []`. `seq-to-str_σ` is the published `seqToStr` (Definition 4.25, with the reversal `rev(W[i])` that the text layer of the manuscript drops). The manuscript's text layer also drops the overlines of `X̄` (reversal) in the patterns `X̄·c`; they are restored here (`X.reverse ++ [c]`), as on the rendered page. `RangeBeg` is the published `rangeBeg`, and `RangeEnd(P, T) = RangeBeg(P, T) + |Occ(P, T)|` is written out with `Occ(P, T) = {j ∈ [1..|T|] : j + |P| ≤ |T| + 1, T[j..j+|P|) = P}` (Definition 3.1). `LF` is the published LF array (Definition 3.16) and `prefix-extension-mapping` the published `prefixExtMap` (Definition 3.30; `none` is `+∞`). The single-symbol pattern `a` is `[a]`, and `overline(X·a)·c` is `(X ++ [a]).reverse ++ [c]`. The statement asserts the unique existence of `a` and, for that `a`, the value of the query; its second coordinate is given as an integer identity (the subtraction is not truncated). -/
theorem lemma_7_23 (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) (X : List ℕ) (hX : IsStr σ X) (hXne : X ≠ []) (hXℓ : X.length < ℓ)
    (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let T := seqToStr σ W
    let c := σ
    let rangeEnd : List ℕ → ℕ := fun P => rangeBeg P T + ((Finset.Icc 1 T.length).filter fun j =>
      j + P.length ≤ T.length + 1 ∧ factor T j (j + P.length) = P).card
    let bX := rangeBeg (X.reverse ++ [c]) T
    let eX := rangeEnd (X.reverse ++ [c])
    (eX < bX + r → prefixExtMap W r X = none) ∧
    (bX + r ≤ eX →
      (∃! a : ℕ, a < σ ∧ rangeBeg [a] T < LF T (bX + r) ∧ LF T (bX + r) ≤ rangeEnd [a]) ∧
      ∀ a : ℕ, a < σ → rangeBeg [a] T < LF T (bX + r) → LF T (bX + r) ≤ rangeEnd [a] →
        ∃ s : ℕ, prefixExtMap W r X = some (a, s) ∧
          (s : ℤ) = (LF T (bX + r) : ℤ) - rangeBeg ((X ++ [a]).reverse ++ [c]) T) := by sorry

end CentralStrQ.Supplement
