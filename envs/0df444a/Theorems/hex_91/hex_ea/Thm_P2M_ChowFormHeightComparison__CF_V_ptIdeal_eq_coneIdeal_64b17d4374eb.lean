-- Prove2me | Theorems.hex_91.hex_ea.Thm_P2M_ChowFormHeightComparison__CF_V_ptIdeal_eq_coneIdeal_64b17d4374eb
-- name    : P2M_ChowFormHeightComparison__CF_V_ptIdeal_eq_coneIdeal_64b17d4374eb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:13:25.082678+00:00
-- url     : https://prove2.me/theorems/91ea0333-1179-5d67-9893-9ccc6b9ff05e
-- title:
--   P2 M Chow Form Height Comparison  CF V pt Ideal eq cone Ideal 64b17d4374eb: P2 M Chow Form Height Comparison  CF V pt Ideal eq cone Ideal 64b17d4374eb
-- statement:
--   The P2 M Chow Form Height Comparison  CF V pt Ideal eq cone Ideal 64b17d4374eb construction uses the P2 M Chow Form Height Comparison  CF V pt Ideal eq cone Ideal 64b17d4374eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinrankEqOfDimZero.lean#L100-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinrankEqOfDimZero.lean#L100-L166

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_3c.hex_cf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinrankEqOfDimZero
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {Z : Scheme.{0}} {B : LB Z} {m : ℕ}
variable {κ : Type} [Field κ] {p : Z ⟶ Sp κ} {s : Fin m → B.Sec}

theorem P2M_ChowFormHeightComparison__CF_V_ptIdeal_eq_coneIdeal_64b17d4374eb (hB : B.IsLB) {k : Fin m} (t : Fin m → Γ(Z, nonzeroLocus (s k)))
    (ht : ∀ j i, resG Z (inf_le_right : nonzeroLocus (s k) ⊓ B.U i ≤ B.U i) ((s j).f i) =
      resG Z (inf_le_left : nonzeroLocus (s k) ⊓ B.U i ≤ nonzeroLocus (s k)) (t j) *
        resG Z (inf_le_right : nonzeroLocus (s k) ⊓ B.U i ≤ B.U i) ((s k).f i))
    (z : Z) (hz : z ∈ nonzeroLocus (s k)) :
    letI := ((Z.evaluation ⊤ z trivial).hom.comp (algX p ⊤)).toAlgebra
    ptIdeal p s z = GlobalTheory.CompHt.coneIdeal κ (fun j => Z.evaluation _ z hz (t j)) ∧ Z.evaluation _ z hz (t k) = 1 := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«ptIdeal_eq_coneIdeal» := P2M_ChowFormHeightComparison__CF_V_ptIdeal_eq_coneIdeal_64b17d4374eb
