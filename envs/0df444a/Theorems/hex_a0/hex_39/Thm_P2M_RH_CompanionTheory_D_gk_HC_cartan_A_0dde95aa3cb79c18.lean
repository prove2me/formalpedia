-- Prove2me | Theorems.hex_a0.hex_39.Thm_P2M_RH_CompanionTheory_D_gk_HC_cartan_A_0dde95aa3cb79c18
-- name    : P2M_RH_CompanionTheory_D_gk_HC_cartan_A_0dde95aa3cb79c18
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:57.890614+00:00
-- url     : https://prove2.me/theorems/a03918b6-18b9-5556-9ef8-9afca85444a1
-- title:
--   P2 M RH Companion Theory D gk HC cartan A 0dde95aa3cb79c18: P2 M RH Companion Theory D gk HC cartan A 0dde95aa3cb79c18
-- statement:
--   The P2 M RH Companion Theory D gk HC cartan A 0dde95aa3cb79c18 construction uses the P2 M RH Companion Theory D gk HC cartan A 0dde95aa3cb79c18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/SobolevApproximation/GelfandCentralHolds.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/SobolevApproximation/GelfandCentralHolds.lean#L42-L49

import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
import Definitions.hex_f3.hex_e1.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_SobApproxHolds
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_94.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CasScalar
import Definitions.hex_69.hex_5a.Def_CompanionTheory_AutomorphicTheory_HarishChandraMultiplicity_HCMult
import Definitions.hex_5b.hex_6d.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_GelfandCentralHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace ComplexOrder
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_RH_CompanionTheory_D_gk_HC_cartan_A_0dde95aa3cb79c18 : Formalism.IndefR.Datum.IsCartanInv (Formalism.REAL.Jm ε) (Formalism.REAL.Jm ε) := by sorry

alias «CompanionTheory».«D».«gk».«HC».«cartan_A» := P2M_RH_CompanionTheory_D_gk_HC_cartan_A_0dde95aa3cb79c18
