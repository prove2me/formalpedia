-- Prove2me | Theorems.hex_b4.hex_6b.Thm_PositivityTheory_ThKEnd_Two_levi_mul
-- name    : PositivityTheory.ThKEnd.Two.levi_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:35.169875+00:00
-- url     : https://prove2.me/theorems/b46b749d-44ad-51d2-bb02-ff5cd64a105b
-- title:
--   Two: levi mul
-- statement:
--   The Two construction uses the levi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StabClosed.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StabClosed.lean#L110-L115

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_e0.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StageSub
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
variable (h : IsCMExt F E σ) (hJ : ∀ i j, σ (W.J j i) = -W.J i j) (hH : IsPlane σ H W W₁)
include h hJ hH
omit h hJ hH

theorem PositivityTheory.ThKEnd.Two.levi_mul {t t' : (AE F E)ˣ} {y y' : UA σ W₁.J} {m m' : UA σ W.J} (a : IsLevi H t y m) (b : IsLevi H t' y' m') :
    IsLevi H (t * t') (y * y') (m * m') := by sorry
