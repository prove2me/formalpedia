-- Prove2me | Theorems.hex_6c.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBO_rr_top_small
-- name    : Formalism.FourierDecayAlt.P.PBO.rr_top_small
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:49:54.291764+00:00
-- url     : https://prove2.me/theorems/6ccf1839-30a6-5b3a-a68d-f6943010fa2b
-- title:
--   PBO: rr top small
-- statement:
--   The PBO construction uses the rr top small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StandardPairingDecay.lean#L54-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StandardPairingDecay.lean#L54-L111

import Definitions.hex_4f.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableOfDecay4
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_ec.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousZetaL
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.PBO.rr_top_small {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter) (h h' : C.LPt) (hh : D.IsLocPt h P.r)
    (Cb : ℝ) (hθ : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hF : KB.CptCoef p.T.base F) (hw : KB.CutWord P p.l0 w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℂ, Complex.normSq c - P.T * P.T' < δ →
      p.RR F (P.r + 1) w (h ++ [(1, c)]) (h' ++ [(1, c)]) = 0 := by sorry
