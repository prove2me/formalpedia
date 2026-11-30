-- Prove2me | Theorems.hex_c1.hex_0c.Thm_GlobalTheory_KeyLine_exists_field_extend
-- name    : GlobalTheory.KeyLine.exists_field_extend
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:21.895819+00:00
-- url     : https://prove2.me/theorems/c10c2d7a-1ea4-54a7-995b-0f8cf1da111a
-- title:
--   Key Line: exists field extend
-- statement:
--   The Key Line construction uses the exists field extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/MemNonzeroLocusOfVia.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/MemNonzeroLocusOfVia.lean#L75-L81

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyViaIsPullback
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZerosStatement
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Polynomial TensorProduct
open GlobalTheory GlobalTheory.KeyLine

theorem GlobalTheory.KeyLine.exists_field_extend {K O : Type} [Field K] [CommRing O] [IsDomain O] (ψ : K[X] →+* O)
    (hψ : Function.Injective ψ) : ∃ (E : Type) (_ : Field E) (ι : O →+* E) (i : RatFunc K →+* E),
      Function.Injective ι ∧ i.comp (algebraMap K[X] (RatFunc K)) = ι.comp ψ := by sorry
