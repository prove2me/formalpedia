-- Prove2me | Theorems.hex_4d.hex_8e.Thm_CentralStrQ_Supplement_lemma_7_10
-- name    : CentralStrQ.Supplement.lemma_7_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:44.372727+00:00
-- url     : https://prove2.me/theorems/4d8e1023-7311-55f8-adcc-3f434c3b6304
-- title:
--   Lemma 7.10 — prefix special predecessor via $\Phi$ on $\mathrm{seq\text{-}to\text{-}str}_\sigma(W)$
-- statement:
--   Let $\sigma\in\mathbb Z_{\ge 2}$ and let $W[1\,.\,.\,m]$ be a sequence of $m\ge\sigma$ strings of common length $\ell\ge 1$ over $[0\,.\,.\,\sigma)$. Let $T=\mathrm{seq\text{-}to\text{-}str}_\sigma(W)\in[0\,.\,.\,2\sigma)^*$ (Definition 4.25: $T=\bigodot_{i=1}^{m}\big(\overline{W[i]}\cdot\sigma\cdot\mathrm{increase}_\sigma(\mathrm{map}_{m,\sigma}(i-1))\big)$, where $\overline{Y}$ is the reversal of $Y$), $k=\lceil\log_\sigma m\rceil$ and $\gamma=\ell+k+1$. For every $i\in[1\,.\,.\,m]$ and $p\in[1\,.\,.\,\ell]$ let
--   $$q=(i-1)\gamma+\ell-p+1,\qquad q'=\Phi_T[q],\qquad i'=\lceil q'/\gamma\rceil .$$
--   Then $q\in[1\,.\,.\,|T|]$, $i'\in[1\,.\,.\,m]$, and
--   $$\text{prefix-special-pred}_W(i,p)=\begin{cases} i' & \text{if } i'<i \text{ and } W[i'][1\,.\,.\,p]=W[i][1\,.\,.\,p],\\ -\infty & \text{otherwise.}\end{cases}$$
--
--   Here $\Phi_T$ is the cyclic lexicographic-predecessor array (Definition 3.18: $\Phi_T[\mathrm{SA}_T[r]]=\mathrm{SA}_T[r-1]$ for $r>1$ and $\Phi_T[\mathrm{SA}_T[1]]=\mathrm{SA}_T[|T|]$), and $\text{prefix-special-pred}_W(i,p)$ is the largest $i'\in[1\,.\,.\,i)$ with $W[i'][1\,.\,.\,p]=W[i][1\,.\,.\,p]$, or $-\infty$ if none exists (Definition 3.30).
--
--   **Formalization Note.** Strings are lists with 1-based positions; $\lceil q'/\gamma\rceil$ is written `(q' + γ - 1) / γ` and $-\infty$ is `⊥ : WithBot ℕ`. The definitions are the published `seqToStr`, `Phi`, `prefixSpecialPred`, `strAt`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 7.10, pp.81–82 (PDF pp.82–83)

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

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 7.10, pp.81–82 (PDF pp.82–83): "Let σ ∈ Z≥2, and let W[1..m] be a sequence of m ≥ σ strings of length ℓ ≥ 1 over alphabet [0..σ). Denote T = seq-to-strσ(W) ∈ [0..2σ)* (Definition 4.25), k = ⌈logσ m⌉, and γ = ℓ + k + 1. For every i ∈ [1..m] and p ∈ [1..ℓ], let q = (i−1)γ + ℓ − p + 1 ∈ [1..|T|], q′ = ΦT[q], and i′ = ⌈q′/γ⌉ ∈ [1..m]. Then, it holds prefix-special-predW(i, p) = i′ if i′ < i and W[i′][1..p] = W[i][1..p], −∞ otherwise."

**Formalization Note.** Strings are `List ℕ` with 1-based positions; a sequence `W[1..m]` of `m` strings of length `ℓ` over `[0..σ)` is `IsSeq σ m ℓ W` (entry `i − 1` of the list is `W[i]`), `X ∈ [0..σ)^+` is `IsStr σ X ∧ X ≠ []`. `seq-to-str_σ` is the published `seqToStr` (Definition 4.25, with the reversal `rev(W[i])` that the text layer of the manuscript drops). The manuscript's text layer also drops the overlines of `X̄` (reversal) in the patterns `X̄·c`; they are restored here (`X.reverse ++ [c]`), as on the rendered page. `RangeBeg` is the published `rangeBeg`, and `RangeEnd(P, T) = RangeBeg(P, T) + |Occ(P, T)|` is written out with `Occ(P, T) = {j ∈ [1..|T|] : j + |P| ≤ |T| + 1, T[j..j+|P|) = P}` (Definition 3.1). `k = ⌈log_σ m⌉` is `Nat.clog σ m`, `⌈q′/γ⌉` is `(q′ + γ − 1) / γ`, `W[i]` is `strAt W i`, `W[i][1..p]` is `(strAt W i).take p`, `Φ` is the published `Phi` (Definition 3.18) and `prefix-special-pred` the published `prefixSpecialPred` (Definition 3.30) with `−∞ = ⊥`. The membership claims `q ∈ [1..|T|]` and `i′ ∈ [1..m]` are part of the conclusion. -/
theorem lemma_7_10 (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) :
    let T := seqToStr σ W
    let k := Nat.clog σ m
    let γ := ℓ + k + 1
    ∀ i p : ℕ, 1 ≤ i → i ≤ m → 1 ≤ p → p ≤ ℓ →
      let q := (i - 1) * γ + ℓ - p + 1
      let q' := Phi T q
      let i' := (q' + γ - 1) / γ
      (1 ≤ q ∧ q ≤ T.length) ∧ (1 ≤ i' ∧ i' ≤ m) ∧
        prefixSpecialPred W i p =
          if i' < i ∧ (strAt W i').take p = (strAt W i).take p then (i' : WithBot ℕ) else ⊥ := by sorry

end CentralStrQ.Supplement
