-- Prove2me | Theorems.hex_83.hex_26.Thm_PositivityTheory_ThKEnd_Two_emb2_mulVec_complement_eq
-- name    : PositivityTheory.ThKEnd.Two.emb2_mulVec_complement_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:10:42.428544+00:00
-- url     : https://prove2.me/theorems/83262162-01da-5937-887f-def13ffe6d31
-- title:
--   Two: emb2 mul Vec complement eq
-- statement:
--   The Two construction uses the emb2 mul Vec complement eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/Emb2DiaMulVecIncVY.lean#L107-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/Emb2DiaMulVecIncVY.lean#L107-L117

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Definitions.hex_75.hex_bd.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_EmbMMul
import Definitions.hex_00.hex_43.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_Emb2DiaMulVecIncVY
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
open scoped TensorProduct NNReal Matrix MatrixGroups Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ d₂ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {W₂ : Spc F E d₂} {H : Plane E d d₁} {H₁ : Plane E d₁ d₂}
variable (h : IsCMExt F E σ) (hJ : ∀ i j, σ (W.J j i) = -W.J i j) (hH : IsPlane σ H W W₁) (hH₁ : IsPlane σ H₁ W₁ W₂)
include h hJ hH hH₁

theorem PositivityTheory.ThKEnd.Two.emb2_mulVec_complement_eq (g : SL(2, AE F E)) (z : Fin d₁ → AE F E) : mat (emb2 h hJ hH hH₁ g) *ᵥ (incM F H.ι *ᵥ z) =
    incM F H.ι *ᵥ (z + ((g.1 1 1 - 1) * fa σ W₁.J z (incV F H₁.y)) • incV F H₁.x -
      ((cA σ ((g⁻¹).1 1 1) - 1) * fa σ W₁.J z (incV F H₁.x)) • incV F H₁.y) + (g.1 0 1 * fa σ W₁.J z (incV F H₁.y)) • incV F H.x -
      (cA σ ((g⁻¹).1 1 0) * fa σ W₁.J z (incV F H₁.x)) • incV F H.y := by sorry
