-- Prove2me | Theorems.hex_87.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBG_beta_congrGV
-- name    : Formalism.FourierDecayAlt.P.PBG.beta_congrGV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:01:30.699809+00:00
-- url     : https://prove2.me/theorems/87ee8fa7-bd48-591f-9035-9c2461a469f0
-- title:
--   PBG: beta congr GV
-- statement:
--   The PBG construction uses the beta congr GV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L219-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L219-L222

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBG.beta_congrGV (Bs : B.RealPlaceData k r Wp Wq) {F₁ F₂ H₁ H₂ : B.Mat k r → (Wq →L[ℂ] Wp)}
    (hF : ∀ g ∈ B.GV k r, F₁ g = F₂ g) (hH : ∀ g ∈ B.GV k r, H₁ g = H₂ g) :
    B.beta Bs F₁ H₁ = B.beta Bs F₂ H₂ := by sorry
