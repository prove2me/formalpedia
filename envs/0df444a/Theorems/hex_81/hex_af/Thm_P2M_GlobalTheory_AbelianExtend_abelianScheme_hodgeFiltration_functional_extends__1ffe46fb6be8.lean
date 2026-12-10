-- Prove2me | Theorems.hex_81.hex_af.Thm_P2M_GlobalTheory_AbelianExtend_abelianScheme_hodgeFiltration_functional_extends__1ffe46fb6be8
-- name    : P2M_GlobalTheory_AbelianExtend_abelianScheme_hodgeFiltration_functional_extends__1ffe46fb6be8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:25:48.680482+00:00
-- url     : https://prove2.me/theorems/81aff0a1-ae3a-56d4-919b-e1332ef0841a
-- title:
--   P2 M Global Theory Abelian Extend abelian Scheme hodge Filtration functional extends  1ffe46fb6be8: P2 M Global Theory Abelian Extend abelian Scheme hodge Filtration functional extends  1ffe46fb6be8
-- statement:
--   The P2 M Global Theory Abelian Extend abelian Scheme hodge Filtration functional extends  1ffe46fb6be8 construction uses the P2 M Global Theory Abelian Extend abelian Scheme hodge Filtration functional extends  1ffe46fb6be8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeHodgeFiltrationFunctionalExtends.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeHodgeFiltrationFunctionalExtends.lean#L44-L59

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_13.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamComparisonBijectiveCupSmooth
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOverOneEqZero
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamFreeOfCrystallineComparisonStatement
import Definitions.hex_ea.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafComparisonInjectiveStatement
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeHodgeFiltrationFunctionalExtends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AbelianExtend
open GlobalTheory.CechDR

theorem P2M_GlobalTheory_AbelianExtend_abelianScheme_hodgeFiltration_functional_extends__1ffe46fb6be8 : GlobalTheory.Published.CrystallineSmoothLift → GlobalTheory.Published.AbelianHodgeDeRham → ∀ (R : Type) [CommRing R]
    (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
    ∀ ψ : F1 (A.hom ≫ 𝟙 (Sp R)) →ₗ[R] R, ∃ H : FirstDeRham (A.hom ≫ 𝟙 (Sp R)) →ₗ[R] R,
      ∀ c : F1 (A.hom ≫ 𝟙 (Sp R)), H c = ψ c := by sorry

alias «GlobalTheory».«AbelianExtend».«abelianScheme_hodgeFiltration_functional_extends'» := P2M_GlobalTheory_AbelianExtend_abelianScheme_hodgeFiltration_functional_extends__1ffe46fb6be8
