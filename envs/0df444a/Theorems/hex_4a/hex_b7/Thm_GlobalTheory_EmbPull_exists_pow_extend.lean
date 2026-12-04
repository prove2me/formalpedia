-- Prove2me | Theorems.hex_4a.hex_b7.Thm_GlobalTheory_EmbPull_exists_pow_extend
-- name    : GlobalTheory.EmbPull.exists_pow_extend
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:46:04.212407+00:00
-- url     : https://prove2.me/theorems/4ab76676-72e3-5b0d-a74f-5c5b04b1a3d5
-- title:
--   Emb Pull: exists pow extend
-- statement:
--   The Emb Pull construction uses the exists pow extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ThetaEmbeddingSectionsBaseChangeAffine.lean#L79-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ThetaEmbeddingSectionsBaseChangeAffine.lean#L79-L113

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EmbPull
open ReciprocityTheory.ChartRestriction.G.Out VVRank TopologicalSpace
variable {X Y Y' : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]

theorem GlobalTheory.EmbPull.exists_pow_extend [CompactSpace Y] [QuasiSeparatedSpace Y] (hL : L.IsLB) {φ : K → (Y ⟶ X)}
    {φ' : K → (Y' ⟶ X)} {ε : K → ℤ} (h : Y' ⟶ Y) [IsOpenImmersion h] (e : ∀ k, h ≫ φ k = φ' k) (a : Γ(Y, ⊤))
    (ha : h.opensRange = Y.basicOpen a) (x : (LB.LinComb L φ' ε).Sec) :
    ∃ (n : ℕ) (u : (LB.LinComb L φ ε).Sec), ∀ j z, z ∈ LB.wchart L φ' j →
      gs (𝟙 _) z (LB.wchart L φ' j) ((pullTo u h e).f j) = gs h z ⊤ a ^ n * gs (𝟙 _) z (LB.wchart L φ' j) (x.f j) := by sorry
