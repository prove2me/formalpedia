-- Prove2me | Theorems.hex_8b.hex_8c.Thm_QuaternionicChiralZeno_thm07_isotropic_pauli_all_order_immunity
-- name    : QuaternionicChiralZeno.thm07_isotropic_pauli_all_order_immunity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:51:08.058503+00:00
-- url     : https://prove2.me/theorems/8b8c1d0b-5f10-5639-b888-1b9b73a0c67e
-- title:
--   Thm07 isotropic pauli all order immunity: Theorem 7: Exact All-Order Coherent Immunity of Isotropic Pauli Channel (gx = gy = gz = g)
-- statement:
--   Theorem 7: Exact All-Order Coherent Immunity of Isotropic Pauli Channel (gx = gy = gz = g).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuaternionicChiralZeno.thm07_isotropic_pauli_all_order_immunity` from `lean/QuaternionicChiralZenoCurvature.lean` (`ARR-2026-6CP940BKE88ET8R2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Reduction, Chiral Curvature Rectification, the Hormander Escape Trichotomy, and the Coherent Quantum Zeno Curvature Deficit for Driven Lindblad Sem", AIRR.SCIENCE record ARR-2026-6CP940BKE88ET8R2, https://airr.science/papers/ARR-2026-6CP940BKE88ET8R2/ — lean/QuaternionicChiralZenoCurvature.lean#L157-L162

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem QuaternionicChiralZeno.thm07_isotropic_pauli_all_order_immunity (g hx hy hz k : Int) :
    pauliMooreDet g g g hx hy hz k = -32 * g * g * g * (k - 3 * g) * (k - 6 * g) * (k - 6 * g) := by sorry
