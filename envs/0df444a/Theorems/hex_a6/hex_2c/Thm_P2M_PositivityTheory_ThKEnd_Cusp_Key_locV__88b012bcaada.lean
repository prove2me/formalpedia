-- Prove2me | Theorems.hex_a6.hex_2c.Thm_P2M_PositivityTheory_ThKEnd_Cusp_Key_locV__88b012bcaada
-- name    : P2M_PositivityTheory_ThKEnd_Cusp_Key_locV__88b012bcaada
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:30:18.674812+00:00
-- url     : https://prove2.me/theorems/a62c2c7d-3492-59f8-ade8-1ea874ba1c6c
-- title:
--   P2 M Positivity Theory Th KEnd Cusp Key loc V  88b012bcaada: P2 M Positivity Theory Th KEnd Cusp Key loc V  88b012bcaada
-- statement:
--   The P2 M Positivity Theory Th KEnd Cusp Key loc V  88b012bcaada construction uses the P2 M Positivity Theory Th KEnd Cusp Key loc V  88b012bcaada property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L471-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L471-L477

import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_5f.hex_f0.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ActsOfReads
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.Key
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SplitFlip PositivityTheory.KCo
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d j : ℕ}
  {W : Spc F E d} {v : Pl F} {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
open PositivityTheory.ThKG

theorem P2M_PositivityTheory_ThKEnd_Cusp_Key_locV__88b012bcaada (hB : ThetaBasic) (hK : KDecay) (hA : IAut) (hT : IsTriple B G X om om') {Φ}
    (hΦ : Φ ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) :
    ∀ᶠ v : Pl F in cofinite, ∀ t : E →ₐ[F] Fv F v, ∃ ι S, G.M'.IsLinBar B.ψ t 1 1 ι ∧ ι (G.M'.vac v) ∈ SB _ ∧
      IsLoc (W := G.W) t (chrW (X.α / X.β) t * apowH (((a + a' : ℕ) : ℂ) / 2))⁻¹ (chrW X.α t * apowH ((a' : ℂ) / 2)) S ∧
        S (ι (G.M'.vac v)) = G.M'.I om' Φ := by sorry

alias «PositivityTheory».«ThKEnd».«Cusp».«Key».«locV'» := P2M_PositivityTheory_ThKEnd_Cusp_Key_locV__88b012bcaada
