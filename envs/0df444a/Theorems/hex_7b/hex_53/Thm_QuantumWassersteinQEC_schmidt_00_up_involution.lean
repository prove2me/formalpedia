-- Prove2me | Theorems.hex_7b.hex_53.Thm_QuantumWassersteinQEC_schmidt_00_up_involution
-- name    : QuantumWassersteinQEC.schmidt_00_up_involution
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:47:25.794497+00:00
-- url     : https://prove2.me/theorems/7b53ffaf-627c-5935-9292-2dadea99a781
-- title:
--   Schmidt 00 up involution: Exact polynomial identity certifying `U_p² = I₂` for the dual block
-- statement:
--   Exact polynomial identity certifying `U_p² = I₂` for the dual block
--       `U_p = [[-√(1-p), √p], [√p, √(1-p)]]` in Theorem 5.1(a):
--       in integer-scaled variables `(a, b, N)` with `a² = (N - p_num)` and `b² = p_num`,
--       the diagonal entry of `U_p²` equals `N` and off-diagonal vanishes identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.schmidt_00_up_involution` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L349-L360

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.schmidt_00_up_involution (a b p_num N : Int)
    (ha : a * a = N - p_num) (hb : b * b = p_num) :
    (-a) * (-a) + b * b = N ∧ (-a) * b + b * a = 0 := by sorry
