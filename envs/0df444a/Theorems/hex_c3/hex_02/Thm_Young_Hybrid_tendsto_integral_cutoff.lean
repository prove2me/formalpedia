-- Prove2me | Theorems.hex_c3.hex_02.Thm_Young_Hybrid_tendsto_integral_cutoff
-- name    : Young.Hybrid.tendsto_integral_cutoff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:49.252141+00:00
-- url     : https://prove2.me/theorems/c302fee4-f4f1-5a10-85f9-26ad75ebbf13
-- title:
--   Dominated convergence along the cutoffs, for a continuous f
-- statement:
--   Dominated convergence along the cutoffs, for a continuous $f$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualLimit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualLimit.lean#L89-L114

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_98.hex_e3.Def_Young_Hybrid_DualLimit
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_b0.hex_fa.Def_Young_Hybrid_SideYoung
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem Young.Hybrid.tendsto_integral_cutoff (T : ℝ) {f : ℝ → ℂ} (hf : Continuous f) {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun n ↦ ∫ t, f t * (cutoff T n t : ℂ) ^ m) atTop (𝓝 (∫ t in dyadic T, f t)) := by sorry
