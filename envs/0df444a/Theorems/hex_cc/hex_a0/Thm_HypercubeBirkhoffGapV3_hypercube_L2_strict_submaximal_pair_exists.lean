-- Prove2me | Theorems.hex_cc.hex_a0.Thm_HypercubeBirkhoffGapV3_hypercube_L2_strict_submaximal_pair_exists
-- name    : HypercubeBirkhoffGapV3.hypercube_L2_strict_submaximal_pair_exists
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:29:23.655923+00:00
-- url     : https://prove2.me/theorems/cca0774d-7b53-5cba-a5a6-b6288defd6a0
-- title:
--   Hypercube L2 strict submaximal pair exists (ARR-2026-1A608PTGTC9XX9JZ)
-- statement:
--   Formalized theorem `HypercubeBirkhoffGapV3.hypercube_L2_strict_submaximal_pair_exists` from **Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels** (`ARR-2026-1A608PTGTC9XX9JZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L577-L651

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.hypercube_L2_strict_submaximal_pair_exists
    (L : Nat) (hL : 2 ≤ L) (σ σ' : Nat → Int)
    (hσ  : ∀ m, m < L → σ m = 1 ∨ σ m = -1)
    (hσ' : ∀ m, m < L → σ' m = 1 ∨ σ' m = -1)
    (inPos : Nat → Bool)
    (jw kw : Nat) (hjw : jw < 2 ^ L) (hkw : kw < 2 ^ L)
    (hpos_w : inPos jw = true) (hneg_w : inPos kw = false) :
    (∃ j0 k0, j0 < 2 ^ L ∧ k0 < 2 ^ L ∧ inPos j0 = true ∧ inPos k0 = false ∧
      hypercubeCrossExp σ σ' (spinBit j0) (spinBit k0) L < 4 * (L : Int)) ∧
    (∃ j1 k1, j1 < 2 ^ L ∧ k1 < 2 ^ L ∧ inPos j1 = true ∧ inPos k1 = false ∧
      -4 * (L : Int) < hypercubeCrossExp σ σ' (spinBit j1) (spinBit k1) L) := by sorry
