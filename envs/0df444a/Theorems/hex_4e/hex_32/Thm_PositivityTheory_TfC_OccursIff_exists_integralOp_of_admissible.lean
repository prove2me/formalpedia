-- Prove2me | Theorems.hex_4e.hex_32.Thm_PositivityTheory_TfC_OccursIff_exists_integralOp_of_admissible
-- name    : PositivityTheory.TfC.OccursIff.exists_integralOp_of_admissible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:02:16.823907+00:00
-- url     : https://prove2.me/theorems/4e324e66-88a3-5cc4-80e6-fab874a696a0
-- title:
--   Occurs Iff: exists integral Op of admissible
-- statement:
--   The Occurs Iff construction uses the exists integral Op of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccursIff.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccursIff.lean#L19-L25

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_3e.hex_3f.Def_Development_WeilBound_CuspidalAdmissibility_OccPair
import Definitions.hex_8a.hex_bc.Def_Development_WeilBound_CuspidalAdmissibility_OccTrace
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Definitions.hex_78.hex_54.Def_Development_WeilBound_CuspidalAdmissibility_OccursIff
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.OccursIff
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.TfC.OccursIff.exists_integralOp_of_admissible {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsHaarMeasure] {X : Type} [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X)
    (hρ : GroundTheory.Automorphic.IsAdmissible ρ) (φ : G → ℂ) (hφ : IsLocallyConstant φ) (hφc : HasCompactSupport φ) :
    ∃ A : X →ₗ[ℂ] X, (∀ (v : X) (l : Module.Dual ℂ X), Integrable (fun g => φ g * l (ρ g v)) m ∧
      l (A v) = ∫ g, φ g * l (ρ g v) ∂m) ∧ FiniteDimensional ℂ (LinearMap.range A) := by sorry
