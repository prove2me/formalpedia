-- Prove2me | Theorems.hex_59.hex_45.Thm_NonlocalBochnerDaviesD4MinimalHealing_hypercube_qn_thermal_exact_spectrum
-- name    : NonlocalBochnerDaviesD4MinimalHealing.hypercube_qn_thermal_exact_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:02:17.307578+00:00
-- url     : https://prove2.me/theorems/594511b5-00e8-579c-b9c4-ce95cd0ca5fb
-- title:
--   Hypercube qn thermal exact spectrum
-- statement:
--   ============================================================================ Theorem 5: Exact All-(n, a, b) Thermal Glauber Hypercube Q_n(a, b) at w = 0^n At w = 0^n (N = 2^n >= 2, a, b > 0): alpha_Q = ((2n-1)*a^2 + 3ab - 2a^2 - 2(n-2)*a^2) / (2a) = (a + 3b)/2 beta_Q  = (-4ab/n * (1 - 1/N)) / (2a) = -(2b/n)*(1 - 1/N) Exact eigenvalues of M^(0^n)(Q_n; a, b): (1) on 1^perp: (a + 3b)/2 (2) on 1:      (a - b)/2 + 2b/N  (= (a - b)/2 + b / 2^{n-1}) Strict dominance: eig(1) < eig(1^perp) for ALL a, b > 0, N >= 2! Sign-change criterion: eig(1) < 0  <=>  N*a < (N - 4)*b (impossible for N <= 4, strictly negative for N >= 8 (n >= 3) iff a/b < 1 - 4/N = 1 - 2^{-(n-2)})! ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlocalBochnerDaviesD4MinimalHealing.hypercube_qn_thermal_exact_spectrum` from `lean/NonlocalBochnerDaviesD4MinimalHealing.lean` (`ARR-2026-598NVGA40Z8Z980X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension ", AIRR.SCIENCE record ARR-2026-598NVGA40Z8Z980X, https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/ — lean/NonlocalBochnerDaviesD4MinimalHealing.lean#L142-L161

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem NonlocalBochnerDaviesD4MinimalHealing.hypercube_qn_thermal_exact_spectrum (n N a b : Int)
    (hN : N ≥ 2) (_ha : a > 0) (hb : b > 0) :
    -- Algebraic simplification of alpha_Q (cleared by 2a):
    (2 * n - 1) * a * a + 3 * a * b - 2 * a * a - 2 * (n - 2) * a * a = a * (a + 3 * b) ∧
    -- Algebraic eigenvalue on 1 (cleared by 2*N):
    N * (a + 3 * b) - 4 * b * (N - 1) = N * (a - b) + 4 * b ∧
    -- Strict dominance eig(1) < eig(1^perp) (cleared: 4*b*(N - 1) > 0):
    4 * b * (N - 1) > 0 ∧
    -- At a = b = 1/2 (cleared by 4*N): N*(a-b) + 4*b = 4*b (i.e. 1/N!)
    (a = b → N * (a - b) + 4 * b = 4 * b) ∧
    -- Critical point identity: N*(a - b) + 4*b = N*a - (N - 4)*b
    N * (a - b) + 4 * b = N * a - (N - 4) * b ∧
    -- Exact crossover between nonlocal w=0^n branch ((a-b)/2 + 2b/N) and 1x1 off-diag branch (((2n+1)a-b)/2):
    --   Cleared by 2*N: N*((2n+1)*a - b) - (N*(a - b) + 4*b) = 2*(n*N*a - 2*b)  (crosses at a/b = 2/(n*N) = 1/(n*2^{n-1})!)
    N * ((2 * n + 1) * a - b) - (N * (a - b) + 4 * b) = 2 * (n * N * a - 2 * b) := by sorry
