-- Prove2me | Theorems.hex_53.hex_fa.Thm_Formalism_FourierDecayAlt_P_TBBx3_posAt_of_module
-- name    : Formalism.FourierDecayAlt.P.TBBx3.posAt_of_module
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:14:19.766517+00:00
-- url     : https://prove2.me/theorems/53faccac-01e2-5c5e-a4ce-db0c4635eeba
-- title:
--   TBBx3: pos At of module
-- statement:
--   The TBBx3 construction uses the pos At of module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadContinuityAtZeroOfStandard.lean#L83-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadContinuityAtZeroOfStandard.lean#L83-L102

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_dd.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadContinuityAtZeroOfStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx3
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.TBBx3.posAt_of_module (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ)
    (N : ℕ) (KK : ∀ j : Fin (P.r + 1), Submodule ℂ (B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)))
    (hnn : ∀ y, 0 ≤ nn y)
    (hM : D.ThmPModule p.T (M.sgn P p.l0) (fun w => TBB.AdmW P p.l0 Y w ∧ w.length ≤ N) KK)
    (hS : D.SliceInClass p.T F (fun _ => 1) (fun w => TBB.AdmW P p.l0 Y w ∧ w.length ≤ N) KK) :
    TBB.PosAt p nn F Y N := by sorry
