-- Prove2me | Theorems.hex_4b.hex_cf.Thm_PositivityTheory_ThKG_Loc_parDec
-- name    : PositivityTheory.ThKG.Loc.parDec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:29:58.384939+00:00
-- url     : https://prove2.me/theorems/4bcffa06-d14b-5c3b-8743-737f69c781bd
-- title:
--   Loc: par Dec
-- statement:
--   The Loc construction uses the par Dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/UnramifiedDeterminedBySphericalHolds.lean#L20-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/UnramifiedDeterminedBySphericalHolds.lean#L20-L98

import Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
import Definitions.hex_0c.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLatWIff
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_b3.hex_c4.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_UnramifiedDeterminedBySphericalHolds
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKG.Tow.Levi
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s : ℕ} {v : Pl F}

theorem PositivityTheory.ThKG.Loc.parDec (hB : B.IsGood σ) (hW : W.IsSkew σ B r s) (hH : H.IsAdapted σ B W W₁ i₀ i₁) {p : UA σ W.J}
    (hp : p ∈ UAt σ W (evFin F v)) {t : (AE F E)ˣ} (ht : mat p *ᵥ incV F H.x = t.1 • incV F H.x) :
    ∃ h₁ ∈ UAt σ W₁ (evFin F v), ∃ m ∈ UAt σ W (evFin F v), IsLevi H t h₁ m ∧ ∃ u ∈ unip σ W H, u ∈ UAt σ W (evFin F v) ∧
      p = u * m := by sorry
