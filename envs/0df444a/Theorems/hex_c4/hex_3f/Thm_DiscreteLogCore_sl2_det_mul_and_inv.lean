-- Prove2me | Theorems.hex_c4.hex_3f.Thm_DiscreteLogCore_sl2_det_mul_and_inv
-- name    : DiscreteLogCore.sl2_det_mul_and_inv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:12:58.269105+00:00
-- url     : https://prove2.me/theorems/c43f46d6-3cf7-5acb-bdaf-890e26fb8d88
-- title:
--   Sl2 det mul and inv: Theorem 1 (Universal 2x2 Determinant Multiplicativity & SL_2(Z) Adjugate Inverse):
-- statement:
--   Theorem 1 (Universal 2x2 Determinant Multiplicativity & SL_2(Z) Adjugate Inverse):
--       For ALL integer matrices A = [[a,b],[c,d]] and B = [[e,f],[g,h]]:
--         (a) det(A * B) = det(A) * det(B);
--         (b) if det(A) = 1, then A * [[d,-b],[-c,a]] = I_2 identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiscreteLogCore.sl2_det_mul_and_inv` from `lean/DiscreteLogCore.lean` (`ARR-2026-2J6J7BBBKX9V5R3K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for Google Research Cogentic's Sub-Quasi-Polynomial Discrete Logarithm Proof", AIRR.SCIENCE record ARR-2026-2J6J7BBBKX9V5R3K, https://airr.science/papers/ARR-2026-2J6J7BBBKX9V5R3K/ (DOI: 10.5281/zenodo.24648952) â€” lean/DiscreteLogCore.lean#L13-L50

import Definitions.hex_47.hex_08.Def_DiscreteLogCore_9V5R3K

open DiscreteLogCore

theorem DiscreteLogCore.sl2_det_mul_and_inv (a b c d e f g h : Int) :
    (det2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) =
      det2 a b c d * det2 e f g h) ∧
    (det2 a b c d = 1 →
      a * d + b * (-c) = 1 ∧ a * (-b) + b * a = 0 ∧
      c * d + d * (-c) = 0 ∧ c * (-b) + d * a = 1) := by sorry
