-- Prove2me | Theorems.hex_5a.hex_c7.Thm_GlobalTheory_GoodMetric_PolyRep_curv_ev
-- name    : GlobalTheory.GoodMetric.PolyRep.curv_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:35:48.497325+00:00
-- url     : https://prove2.me/theorems/5ac71c6f-770a-559c-8c47-93f24449b625
-- title:
--   Poly Rep: curv ev
-- statement:
--   The Poly Rep construction uses the curv ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernConnectionCurvaturePolyRepEval.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernConnectionCurvaturePolyRepEval.lean#L98-L105

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_00.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernConnectionCurvaturePolyRepEval
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
variable {ι : Type} [Fintype ι] {m : ι → ℕ} (ρ : PolyRep m)

theorem GlobalTheory.GoodMetric.PolyRep.curv_ev {G : E → Mat m ℂ} {v : E} (h : ∀ τ, MContDiffAt 2 (fun w => G w τ) v)
    (hv : ∀ τ, (G v τ).det ≠ 0) (ξ η : E) :
    curv (fun w => ρ.ev (G w)) v ξ η = ρ.lie (fun τ => curv (fun w => G w τ) v ξ η) := by sorry
