-- Prove2me | Theorems.hex_97.hex_68.Thm_PositivityTheory_ThKEnd_Two_mat_emb2_eq_embM
-- name    : PositivityTheory.ThKEnd.Two.mat_emb2_eq_embM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:11:24.654619+00:00
-- url     : https://prove2.me/theorems/9768b48b-9e42-5e23-9c4f-9d275d5225d9
-- title:
--   Two: mat emb2 eq emb M
-- statement:
--   The Two construction uses the mat emb2 eq emb M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/Emb2DiaMulVecIncVY.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/Emb2DiaMulVecIncVY.lean#L76-L78

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Definitions.hex_75.hex_bd.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_EmbMMul
import Definitions.hex_00.hex_43.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_Emb2DiaMulVecIncVY
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_20.hex_df.Thm_PositivityTheory_ThKEnd_Two_Dual_map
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

theorem PositivityTheory.ThKEnd.Two.mat_emb2_eq_embM (g : SL(2, AE F E)) : mat (emb2 h hJ hH hH₁ g) = embM (cA σ) (incM F W.J) (cols (incV F H.x) (incM F H.ι *ᵥ incV F H₁.x))
    (cols (incV F H.y) (incM F H.ι *ᵥ incV F H₁.y)) g.1 ((g⁻¹).1.map (cA σ))ᵀ := by sorry
