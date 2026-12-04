-- Prove2me | Theorems.hex_58.hex_c3.Thm_PositivityTheory_ThKEnd_Two_split_sub
-- name    : PositivityTheory.ThKEnd.Two.split_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:06:10.529025+00:00
-- url     : https://prove2.me/theorems/58c328af-0014-58a8-bf15-c29aa65dbebb
-- title:
--   Two: split sub
-- statement:
--   The Two construction uses the split sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/SigSplitOf.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/SigSplitOf.lean#L25-L36

import Definitions.hex_a5.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SigSplit
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_df.hex_4d.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SigSplitOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG

theorem PositivityTheory.ThKEnd.Two.split_sub {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
    {a a' d₁ r s : ℕ} {W : Spc F E (a + a')} {W₁ : Spc F E d₁} {H : Plane E (a + a') d₁} {X : Chars F E} (hC : CTBasic)
    (hB : B.IsGood σ) (hW : W.IsSkew σ B r s) (p : IsPlane σ H W W₁) {f g fa fb ga gb : UA σ W.J → ℂ} (hf : IsAut f) (hg : IsAut g)
    (k1 : Split2 W₁ H X f fa fb) (k2 : Split2 W₁ H X g ga gb) (y : UA σ W.J) :
    ∃ A C, Split2 W₁ H X (fun x => (f - g) (x * y)) A C := by sorry
