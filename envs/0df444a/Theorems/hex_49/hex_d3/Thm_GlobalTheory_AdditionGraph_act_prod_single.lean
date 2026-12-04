-- Prove2me | Theorems.hex_49.hex_d3.Thm_GlobalTheory_AdditionGraph_act_prod_single
-- name    : GlobalTheory.AdditionGraph.act_prod_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T12:32:53.003231+00:00
-- url     : https://prove2.me/theorems/49d3cf61-8fd7-5816-bef2-aeb33b289032
-- title:
--   Addition Graph: act prod single
-- statement:
--   The Addition Graph construction uses the act prod single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SectionsDimAdditionGraphPrincipalPolarisation.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SectionsDimAdditionGraphPrincipalPolarisation.lean#L56-L68

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalPolarisationVolumeFormSymmetricAmpleStatement
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsCountSqEqDetFormOnTorsionStatement
import Definitions.hex_5e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SqIsPowGrp
import Definitions.hex_11.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsDimAdditionGraphPrincipalPolarisation
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
open GlobalTheory GlobalTheory.AdditionGraph
open GlobalTheory.CechPic
open scoped Kronecker
variable {G H σ κ : Type} [CommGroup G] [CommGroup H] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.AdditionGraph.act_prod_single (Φ : H ≃* (σ → G)) {k : ℕ} (pt : κ → G) (h : ∀ j, pt j ^ k = 1) (C : Matrix σ σ ℕ)
    (s : H → H) (hs : ∀ y b, Φ (s y) b = ∏ a, Φ y a ^ C b a) (x : σ × κ) :
    s (Φ.symm (Pi.mulSingle x.1 (pt x.2))) = ∏ x' : σ × κ, Φ.symm (Pi.mulSingle x'.1 (pt x'.2)) ^
      ((C.map (Nat.cast : ℕ → ZMod k) ⊗ₖ (1 : Matrix κ κ (ZMod k))) x' x).val := by sorry
