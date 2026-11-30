-- Prove2me | Theorems.hex_68.hex_b0.Thm_P2M_RH_CompanionTheory_D_gk_HC_isGRep_A_0645117c1c8c571c
-- name    : P2M_RH_CompanionTheory_D_gk_HC_isGRep_A_0645117c1c8c571c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:57.933912+00:00
-- url     : https://prove2.me/theorems/68b094d9-e237-5eaa-9d20-2e0b28c4fe59
-- title:
--   P2 M RH Companion Theory D gk HC is GRep A 0645117c1c8c571c: P2 M RH Companion Theory D gk HC is GRep A 0645117c1c8c571c
-- statement:
--   The P2 M RH Companion Theory D gk HC is GRep A 0645117c1c8c571c construction uses the P2 M RH Companion Theory D gk HC is GRep A 0645117c1c8c571c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/SobolevApproximation/GelfandCentralHolds.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/SobolevApproximation/GelfandCentralHolds.lean#L38-L40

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

theorem P2M_RH_CompanionTheory_D_gk_HC_isGRep_A_0645117c1c8c571c (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) :
    Formalism.IndefR.Tow.SobPf.IsGRep (Formalism.REAL.Jm ε) σ := by sorry

alias «CompanionTheory».«D».«gk».«HC».«isGRep_A» := P2M_RH_CompanionTheory_D_gk_HC_isGRep_A_0645117c1c8c571c
