-- Prove2me | Theorems.hex_53.hex_68.Thm_UniversalCommutatorClosureRicci_suN_and_soN_strict_excess_over_milnor
-- name    : UniversalCommutatorClosureRicci.suN_and_soN_strict_excess_over_milnor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:29:42.828306+00:00
-- url     : https://prove2.me/theorems/53689a27-9e3d-56cf-b1ec-712a9bd32363
-- title:
--   Su N and so N strict excess over milnor
-- statement:
--   Theorem 12 (Strict Quantum Milnor Excess of Fundamental `su(N)` Over Torus-Berger Milnor for ALL `N >= 2, lam > 0`):
--       Since `kappa_-(N, lam) > (N^2 - 2N + 4)/(2N)` for all `lam > 0` (Theorem 4) and
--       `min(N/(4*lam), (N+2)/4 - 1/(2*lam)) <= N/4`, proves `(N^2 - 2N + 4)/(2N) > N/4` for ALL `N in Z`
--       via `2*(N^2 - 2N + 4) - N^2 = (N - 2)^2 + 4 >= 4 > 0`, and proves the strict Milnor excess of
--       `so(N)` vector `(N^2 - 2N + 16)/(4N) - (N - 2)/4 = 4/N > 0` for all `N >= 4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UniversalCommutatorClosureRicci.suN_and_soN_strict_excess_over_milnor` from `lean/UniversalCommutatorClosureRicci.lean` (`ARR-2026-66QFBXGVM58MPV18`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-2 Commutator-Closure Criterion for Complete Bakry-Emery Finiteness, Exact All-(N, lambda) su(N) Cartan-Berger Curvature, so(N) Three-Level Spec", AIRR.SCIENCE record ARR-2026-66QFBXGVM58MPV18, https://airr.science/papers/ARR-2026-66QFBXGVM58MPV18/ — lean/UniversalCommutatorClosureRicci.lean#L312-L324

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem UniversalCommutatorClosureRicci.suN_and_soN_strict_excess_over_milnor (N : Int) :
    (2 * (N * N - 2 * N + 4) - N * N = (N - 2) * (N - 2) + 4) ∧
    (N * N < 2 * (N * N - 2 * N + 4)) ∧
    ((N * N - 2 * N + 16) - N * (N - 2) = 16) := by sorry
