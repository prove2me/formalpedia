-- Prove2me | Theorems.hex_82.hex_20.Thm_NonTracialAsymmetricBsm_thm29_wf4_short_shell_and_tricritical_71_72
-- name    : NonTracialAsymmetricBsm.thm29_wf4_short_shell_and_tricritical_71_72
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:17:31.3287+00:00
-- url     : https://prove2.me/theorems/8220c086-c5e8-5b50-aa3f-759c113779e4
-- title:
--   Thm29 wf4 short shell and tricritical 71 72: Theorem 29 (Short-Shell Positivity on 0 < be <= al, Glauber Weak-Coupling Short-Shell Closure,
-- statement:
--   Theorem 29 (Short-Shell Positivity on 0 < be <= al, Glauber Weak-Coupling Short-Shell Closure,
--       and Exact Tricritical Asymptotic Rational Threshold z_c^triv(inf) = 71/72):
--       For ALL 0 < be <= al:
--       (1) Short-shell P_vec(be, al) > 0 and S2_num(be, al) > 0 unconditionally, so
--           M^(w_S)(al, be) > 0 <=> N_triv(be, al) > 0;
--       (2) Under Glauber weak coupling 0 < be <= al <= 6/5 (5*alN <= 6*D), wf4TrivDetHom(beN, alN, D) > 0
--           unconditionally, closing all-temperature Glauber positivity on BOTH shells;
--       (3) Leading O(g^7) term of N_triv(be, al) is 36*be^3*al^3*(72*be - 71*al), giving
--           asymptotic strong-coupling threshold z_c^triv(inf) = 71/72!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm29_wf4_short_shell_and_tricritical_71_72` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L736-L826

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm29_wf4_short_shell_and_tricritical_71_72 (beN alN D : Int)
    (hbe : 0 < beN) (hal : beN ≤ alN) (hD : 0 < D) :
    0 < wf4VecDetHom beN alN D ∧
    0 < 14 * beN * alN ^ 2 - 6 * beN ^ 2 * alN + 15 * beN * alN * D + 18 * alN * D ^ 2 - 6 * beN * D ^ 2 + 15 * D ^ 3 ∧
    (5 * alN ≤ 6 * D → 0 < wf4TrivDetHom beN alN D) ∧
    (2592 * beN - 2556 * alN = 36 * (72 * beN - 71 * alN)) := by sorry
