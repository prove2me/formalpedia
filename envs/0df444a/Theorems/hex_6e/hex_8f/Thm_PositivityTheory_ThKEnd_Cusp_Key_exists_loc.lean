-- Prove2me | Theorems.hex_6e.hex_8f.Thm_PositivityTheory_ThKEnd_Cusp_Key_exists_loc
-- name    : PositivityTheory.ThKEnd.Cusp.Key.exists_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:31:06.948675+00:00
-- url     : https://prove2.me/theorems/6e8f1685-2e4d-5e1c-97da-b18ee5eeab13
-- title:
--   Key: exists loc
-- statement:
--   The Key construction uses the exists loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L167-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L167-L203

import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_5f.hex_f0.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ActsOfReads
import Theorems.hex_4d.hex_74.Thm_GlobalTheory_AmpleLocal_Sc_exists_loc
import Theorems.hex_0b.hex_76.Thm_GlobalTheory_AmpleLocal_exists_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_SectionRingIso_exists_loc
import Theorems.hex_12.hex_59.Thm_GlobalTheory_SelectIdem_exists_loc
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
open scoped Classical
variable {B : Base F E} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}

theorem PositivityTheory.ThKEnd.Cusp.Key.exists_loc (hT : ThetaBasic) (hp : IsPair B M χX χW om r s r' s') {C : Submodule ℂ (Fn F n d)} (hs : C ≤ schA F _)
    (hc : ∀ Φ ∈ C, M.Conv om Φ) (ha : ∀ Φ ∈ C, IsAut (W := W) (M.I om Φ)) {Φ} (hΦ : Φ ∈ slots M.vac C) :
    ∀ᶠ v : Pl F in cofinite, ∀ t : E →ₐ[F] Fv F v, ∃ ι S, M.IsLinBar B.ψ t 1 1 ι ∧ ι (M.vac v) ∈ SB _ ∧
      IsLoc (W := W) t (chrW χW t * apowH ((d : ℂ) / 2))⁻¹ (chrW χX t * apowH ((n : ℂ) / 2)) S ∧ S (ι (M.vac v)) = M.I om Φ := by sorry
