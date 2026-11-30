-- Prove2me | Theorems.hex_a6.hex_02.Thm_P2M_CompanionTheory_Lime_T3_norm_mul_near__99d3b2ee63a8
-- name    : P2M_CompanionTheory_Lime_T3_norm_mul_near__99d3b2ee63a8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:47:21.608671+00:00
-- url     : https://prove2.me/theorems/a6028e82-6bea-5385-84f4-2a971f3a8ca5
-- title:
--   P2 M Companion Theory Lime T3 norm mul near  99d3b2ee63a8: P2 M Companion Theory Lime T3 norm mul near  99d3b2ee63a8
-- statement:
--   The P2 M Companion Theory Lime T3 norm mul near  99d3b2ee63a8 construction uses the P2 M Companion Theory Lime T3 norm mul near  99d3b2ee63a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/HasDerivAtCurve.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/HasDerivAtCurve.lean#L110-L113

import Definitions.hex_88.hex_9e.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_IntegrableOfDec
import Definitions.hex_4e.hex_ca.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HasDerivAtCurve
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_34.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_dS_eq_actM
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM dS IsSmoothVecU mem_smD_iff isDerivedOn_smE dS_eq_actM)
variable {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)}
open scoped Matrix.Norms.Frobenius

theorem P2M_CompanionTheory_Lime_T3_norm_mul_near__99d3b2ee63a8 {x M : Matrix (Fin m) (Fin m) ℂ} {a : ℝ} (hx : ‖x - 1‖ ≤ a) : ‖M * x‖ ≤ (1 + a) * ‖M‖ := by sorry

alias «CompanionTheory».«Lime».«T3».«norm_mul_near'» := P2M_CompanionTheory_Lime_T3_norm_mul_near__99d3b2ee63a8
