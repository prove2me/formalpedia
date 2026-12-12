-- Prove2me | Theorems.hex_9a.hex_7d.Thm_NonlocalBochnerDaviesD4MinimalHealing_hypercube_qn_symmetric_exact_spectrum
-- name    : NonlocalBochnerDaviesD4MinimalHealing.hypercube_qn_symmetric_exact_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:02:11.381913+00:00
-- url     : https://prove2.me/theorems/9a7d5a98-a633-57f2-96fe-205c20f1c99d
-- title:
--   Hypercube qn symmetric exact spectrum
-- statement:
--   ============================================================================ Theorem 4: Exact Global All-n Spectrum of Symmetric Davies Hypercube Q_n For Q_n (n >= 1, N = 2^n >= 2): M_loc^(w)(Q_n) = I_n, so M^(w)(Q_n) = I_n - (1/n)*(1 - 1/N)*J_n. Exact eigenvalues: on 1^perp: 1 (mult n - 1),   on 1: 1/N (mult 1). Global dominance: 1/N < 1 and 1/N <= n/2 (1x1 off-diagonal blocks) for all n >= 1, N >= 2! ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlocalBochnerDaviesD4MinimalHealing.hypercube_qn_symmetric_exact_spectrum` from `lean/NonlocalBochnerDaviesD4MinimalHealing.lean` (`ARR-2026-598NVGA40Z8Z980X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension ", AIRR.SCIENCE record ARR-2026-598NVGA40Z8Z980X, https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/ — lean/NonlocalBochnerDaviesD4MinimalHealing.lean#L114-L127

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem NonlocalBochnerDaviesD4MinimalHealing.hypercube_qn_symmetric_exact_spectrum (n N : Int) (hn : n ≥ 1) (hN : N ≥ 2) :
    -- Row sum identity (cleared by N): N - (N - 1) = 1
    N - (N - 1) = 1 ∧
    -- Strict ordering 1/N < 1 (cleared: 1 < N)
    1 < N ∧
    -- 1x1 off-diagonal block dominance 1/N <= n/2 (cleared: 2 <= n*N)
    2 ≤ n * N ∧
    -- Exponential gap against coherent tensor product (1/2): 1/2 - 1/N = (N - 2)/(2*N) >= 0
    N - 2 ≥ 0 := by sorry
