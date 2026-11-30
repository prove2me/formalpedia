-- Prove2me | Theorems.hex_5b.hex_ec.Thm_CentralStrQ_Supplement_lemma_7_32
-- name    : CentralStrQ.Supplement.lemma_7_32
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:19.495178+00:00
-- url     : https://prove2.me/theorems/5bec2b02-9cf6-575a-a659-19b0b6827cf7
-- title:
--   Lemma 7.32 — prefix contraction mapping via $\mathrm{LF}^{-1}$ queries on $\mathrm{seq\text{-}to\text{-}str}_\sigma(W)$
-- statement:
--   Let $\sigma\in\mathbb Z_{\ge 2}$ and let $W[1\,.\,.\,m]$ be a sequence of $m\ge\sigma$ strings of common length $\ell\ge 1$ over $[0\,.\,.\,\sigma)$. Let $T=\mathrm{seq\text{-}to\text{-}str}_\sigma(W)\in[0\,.\,.\,2\sigma)^*$ (Definition 4.25: $T=\bigodot_{i=1}^{m}\big(\overline{W[i]}\cdot c\cdot\mathrm{increase}_\sigma(\mathrm{map}_{m,\sigma}(i-1))\big)$ with $c=\sigma$ and $\overline{Y}$ the reversal of $Y$). For every $X\in[0\,.\,.\,\sigma)^+$ with $2\le|X|\le\ell$ and every $r\in[1\,.\,.\,m]$, let $Y=X[1\,.\,.\,|X|)$ (i.e. $X$ without its last symbol), $b_X=\mathrm{RangeBeg}(\overline X\cdot c,T)$, $e_X=\mathrm{RangeEnd}(\overline X\cdot c,T)$ and $b_Y=\mathrm{RangeBeg}(\overline Y\cdot c,T)$ (Definition 3.1). Then
--   $$\text{prefix-contraction-mapping}_W(r,X)=\begin{cases}\mathrm{LF}^{-1}_T[b_X+r]-b_Y & \text{if } b_X+r\le e_X,\\ +\infty & \text{otherwise.}\end{cases}$$
--
--   Here $\mathrm{LF}^{-1}_T$ is the inverse of the LF permutation (Definition 3.17: $\mathrm{LF}^{-1}_T[\mathrm{SA}^{-1}_T[j]]=\mathrm{SA}^{-1}_T[j+1]$ for $j<|T|$), and, with $j=\text{prefix-select}_W(r,X)$, $\text{prefix-contraction-mapping}_W(r,X)=\text{prefix-special-rank}_W(j,|X|-1)$, or $+\infty$ if $j=\infty$ (Definition 3.30).
--
--   **Formalization Note.** $+\infty$ is `none`; the identity is stated over $\mathbb Z$. The overlines (reversals), lost in the text layer of the manuscript, are restored as on the rendered page. The definitions are the published `seqToStr`, `rangeBeg`, `factor`, `LFinv`, `prefixContrMap`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 7.32, pp.120–121 (PDF pp.121–122)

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

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 7.32, pp.120–121 (PDF pp.121–122): "Let σ ∈ Z≥2, and let W[1..m] be a sequence of m ≥ σ strings of length ℓ ≥ 1 over alphabet [0..σ). Denote T = seq-to-strσ(W) ∈ [0..2σ)* (Definition 4.25), and denote c = σ. For every X ∈ [0..σ)+ satisfying 2 ≤ |X| ≤ ℓ and every r ∈ [1..m], denote Y = X[1..|X|), bX = RangeBeg(X̄·c, T), eX = RangeEnd(X̄·c, T), and bY = RangeBeg(Ȳ·c, T) (Definition 3.1). Then, it holds prefix-contraction-mappingW(r, X) = LF⁻¹T[bX + r] − bY if bX + r ≤ eX, +∞ otherwise."

**Formalization Note.** Strings are `List ℕ` with 1-based positions; a sequence `W[1..m]` of `m` strings of length `ℓ` over `[0..σ)` is `IsSeq σ m ℓ W` (entry `i − 1` of the list is `W[i]`), `X ∈ [0..σ)^+` is `IsStr σ X ∧ X ≠ []`. `seq-to-str_σ` is the published `seqToStr` (Definition 4.25, with the reversal `rev(W[i])` that the text layer of the manuscript drops). The manuscript's text layer also drops the overlines of `X̄` (reversal) in the patterns `X̄·c`; they are restored here (`X.reverse ++ [c]`), as on the rendered page. `RangeBeg` is the published `rangeBeg`, and `RangeEnd(P, T) = RangeBeg(P, T) + |Occ(P, T)|` is written out with `Occ(P, T) = {j ∈ [1..|T|] : j + |P| ≤ |T| + 1, T[j..j+|P|) = P}` (Definition 3.1). `Y = X[1..|X|)` is `X.dropLast`. `LF⁻¹` is the published `LFinv` (Definition 3.17) and `prefix-contraction-mapping` the published `prefixContrMap` (Definition 3.30; `none` is `+∞`). The identity is stated over `ℤ` (the query value is cast to `ℤ`), so the subtraction is not truncated. -/
theorem lemma_7_32 (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) (X : List ℕ) (hX : IsStr σ X) (hX2 : 2 ≤ X.length) (hXℓ : X.length ≤ ℓ)
    (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let T := seqToStr σ W
    let c := σ
    let Y := X.dropLast
    let bX := rangeBeg (X.reverse ++ [c]) T
    let eX := rangeBeg (X.reverse ++ [c]) T + ((Finset.Icc 1 T.length).filter fun j =>
      j + (X.reverse ++ [c]).length ≤ T.length + 1 ∧
        factor T j (j + (X.reverse ++ [c]).length) = X.reverse ++ [c]).card
    let bY := rangeBeg (Y.reverse ++ [c]) T
    (prefixContrMap W r X).map (fun s => (s : ℤ)) =
      if bX + r ≤ eX then some ((LFinv T (bX + r) : ℤ) - bY) else none := by sorry

end CentralStrQ.Supplement
