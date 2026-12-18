-- Prove2me | Theorems.hex_c0.hex_08.Thm_TransvCZAlmostGood_corollary_4_3
-- name    : TransvCZAlmostGood.corollary_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:33.151553+00:00
-- url     : https://prove2.me/theorems/c008157b-c729-527d-b787-896e64ae010e
-- title:
--   Corollary 4.3 — 2D extendability and $\rho(C_1^\perp,C_2^\perp)\ge\epsilon^2/(2(2^2+1)^2)$ (corrected: roundings in (4.21))
-- statement:
--   Let $C_1,C_2$ be the punctured RS codes of dimension $m$ on evaluation sets with the property of Lemma 4.2, and let $\epsilon>0$ satisfy (4.21). Then
--   1. every $\epsilon$-closed $M\subseteq[n]^2$ is extendable for $C_1\otimes C_2$;
--   2. $$\rho(C_1^\perp,C_2^\perp)\ge\frac{\epsilon^2}{2(2^2+1)^2}.\tag{4.25}$$
--
--   Here $\epsilon$ depends only on $\nu$ (with $m=\nu n$); this is the two-dimensional case of Theorem 1.2.
--
--   Differences from the source:
--   - reading: "the evaluation sets in Lemma 4.2" → any distinct evaluation sets with the conclusion of Lemma 4.2 (`Lemma42Prop`); reason: the corollary uses only that conclusion
--   - reading: ϵ (a small constant) → 0 < ϵ; reason: for ϵ ≤ 0 the only ϵ-closed set is the whole grid and the bounds ϵ^t/… are meaningless; the paper always takes ϵ small and positive
--   - correction: (4.21)/(4.49) in real numbers, "roundings omitted" (p. 19, 22) → ϵn, √(2ϵ)n, (6ϵ)^{1/3}n replaced by their ceilings (Cond421, Cond449); reason: p. 19: "we should take the smallest integers greater than each of these numbers, but this slight difference is omitted"; the proof uses the integer quantities ⌈ϵn⌉-1 ≥ Δ(M'), D_2 ≤ ⌈√(2ϵ)n⌉; excluded: the ϵ for which only the unrounded inequality holds
--   - encoding: ρ(C_1,…,C_t) ≥ v → IsProductExpanding v (C_1,…,C_t); reason: ρ(·) is the largest ρ for which the codes are ρ-product-expanding (the maximum exists over a finite field), so ρ ≥ v iff v-product-expanding
--   - encoding: evaluation sets {y_b}, {z_c} and the codes C_2 ⊗ C_3 → x 0 = y, x 1 = z (injective maps Fin n → F) and grid points Fin 2 → Fin n; reason: index shift only (Corollary 4.3 calls the same codes C_1, C_2)
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Corollary 4.3, eq. (4.25), p. 20

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

open RandProdExp.TwoSided in
/-- Corollary 4.3: for evaluation sets as in Lemma 4.2 and `ϵ` satisfying (4.21), every `ϵ`-closed
`M ⊆ [n]^2` is extendable for `C_1 ⊗ C_2`, and `ρ(C_1^⊥, C_2^⊥) ≥ ϵ^2 / (2(2^2+1)^2)` (eq. (4.25)). -/
theorem corollary_4_3 {F : Type} [Field F] [Fintype F] [CharP F 2] (n m : ℕ)
    (x : Fin 2 → Fin n → F) (hx : ∀ j, Function.Injective (x j)) (hgood : Lemma42Prop x m)
    (ε : ℝ) (hε : 0 < ε) (hcond : Cond421 ε n m) :
    (∀ M : Set (Fin 2 → Fin n), EpsClosed ε M → Extendable M (fun j => rsCode (x j) m)) ∧
      IsProductExpanding (ε ^ 2 / (2 * (2 ^ 2 + 1) ^ 2))
        (fun j => GoodQLTC.dualCode (rsCode (x j) m)) := by sorry

end TransvCZAlmostGood
