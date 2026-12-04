-- Prove2me | Theorems.hex_53.hex_45.Thm_CompanionTheory_BpCpt_NFId_jacobi_field_square_integrable
-- name    : CompanionTheory.BpCpt.NFId.jacobi_field_square_integrable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:21:20.975643+00:00
-- url     : https://prove2.me/theorems/5345667d-455b-5eb9-9ec8-dda74140e114
-- title:
--   NFId: jacobi field square integrable
-- statement:
--   The NFId construction uses the jacobi field square integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/JacobiFieldSquareIntegrable.lean#L27-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/JacobiFieldSquareIntegrable.lean#L27-L61

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_d9.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERAsm
import Definitions.hex_1f.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
import Definitions.hex_28.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjS
import Definitions.hex_fe.hex_d5.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_JacobiFieldSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.BpCpt CompanionTheory.BpCpt.NFId
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem CompanionTheory.BpCpt.NFId.jacobi_field_square_integrable (D : RealPlaceData k r Wp Wq) {A : ℝ} (hA : AB k r ≤ A) {F : Mat k r → (Wq →L[ℂ] Wp)} (hF : InCC A 5 F) :
    AEStronglyMeasurable (fun q => hsVec (JF D F (gq D q))) (volume.restrict (Qset D)) ∧
      Integrable (fun q => bcWeight k r (Tz k r D.z) (Tz k r D.z') q * ‖hsVec (JF D F (gq D q))‖ ^ 2)
        (volume.restrict (Qset D)) := by sorry
