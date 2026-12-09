-- Prove2me | Theorems.hex_8d.hex_83.Thm_GlobalTheory_CuspLimit_tendsto_dirichlet
-- name    : GlobalTheory.CuspLimit.tendsto_dirichlet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:35:37.699926+00:00
-- url     : https://prove2.me/theorems/8d83c86d-fc1f-5aa8-a722-d0353953b1b4
-- title:
--   Cusp Limit: tendsto dirichlet
-- statement:
--   The Cusp Limit construction uses the tendsto dirichlet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FourierJacobiConstantTermEqZeroOfFlowLine.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FourierJacobiConstantTermEqZeroOfFlowLine.lean#L11-L39

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_3e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourierJacobiConstantTermEqZeroOfFlowLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom Filter Topology
open GlobalTheory GlobalTheory.CuspLimit
open Classical

theorem GlobalTheory.CuspLimit.tendsto_dirichlet {ι : Type*} (A : ι → ℂ) (a : ι → ℝ) (F : ℝ → ℂ) (T : ℝ)
    (ha : ∀ i, A i ≠ 0 → 0 ≤ a i)
    (hs : ∀ t, T < t → HasSum (fun i => A i * (Real.exp (-(a i * t)) : ℂ)) (F t)) :
    Tendsto F atTop (𝓝 (∑' i, if a i = 0 then A i else 0)) := by sorry
