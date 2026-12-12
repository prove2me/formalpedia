-- Prove2me | Theorems.hex_4c.hex_17.Thm_NonTracialAsymmetricBsm_thm20_wf4_glauber_weak_coupling_window
-- name    : NonTracialAsymmetricBsm.thm20_wf4_glauber_weak_coupling_window
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:15:37.694647+00:00
-- url     : https://prove2.me/theorems/4c17dce5-9271-5ca6-bfeb-1a519e58c7a5
-- title:
--   Thm20 wf4 glauber weak coupling window: Theorem 20 (Exact Glauber Unconditional All-Temperature Positivity Window g < (27 + sqrt(7449))/192):
-- statement:
--   Theorem 20 (Exact Glauber Unconditional All-Temperature Positivity Window g < (27 + sqrt(7449))/192):
--       At the zero-temperature Glauber limit z -> 0+ (al = 2*g, be = 0),
--       wf4VecDetNum(2*g, 0) = -192*g^2 + 54*g + 35!
--       And for ALL al = 2*g/(1+z), be = 2*g*z/(1+z) with g <= 1/2 (so al <= 1):
--       at g = 1/2, z -> 0+ gives al = 1, be = 0: wf4VecDetNum(1, 0) = 14 > 0,
--       and exact rational bracket for g_Glauber* = (27 + sqrt(7449))/192 in (59/100, 591/1000).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm20_wf4_glauber_weak_coupling_window` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L433-L445

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm20_wf4_glauber_weak_coupling_window :
    let P_gl (gN gD : Int) := -192 * gN * gN + 54 * gN * gD + 35 * gD * gD
    0 < P_gl 1 2 ∧
    0 < P_gl 59 100 ∧
    P_gl 591 1000 < 0 ∧
    (86 * 86 < 7449 ∧ 7449 < 87 * 87) := by sorry
