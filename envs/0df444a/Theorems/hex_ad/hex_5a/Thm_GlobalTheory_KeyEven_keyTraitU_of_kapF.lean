-- Prove2me | Theorems.hex_ad.hex_5a.Thm_GlobalTheory_KeyEven_keyTraitU_of_kapF
-- name    : GlobalTheory.KeyEven.keyTraitU_of_kapF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:39:48.603031+00:00
-- url     : https://prove2.me/theorems/ad5a1fb1-ae48-5f25-97b4-d51c6f6ad04b
-- title:
--   Key Even: key Trait U of kap F
-- statement:
--   The Key Even construction uses the key Trait U of kap F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUnitUniformisedOfAbsValueOne.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUnitUniformisedOfAbsValueOne.lean#L20-L33

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_33.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNonzeroFibresUnitMultipleThetaSeriesStatement
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteAlgClosedFieldDvrEmbeddingStatement
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfNormOneFractionRingDvrStatement
import Definitions.hex_bf.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSectionExpandsIntegrallyGenericFibreStatement
import Definitions.hex_3c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataValuesUltrametricStatement
import Definitions.hex_bd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HvHolds
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_b1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUnitUniformisedOfAbsValueOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.KeyEven

theorem GlobalTheory.KeyEven.keyTraitU_of_kapF : ∀ κ : Rule, MBLow.KapF κ → KeyTraitU κ := by sorry
