-- Prove2me | Theorems.hex_50.hex_6c.Thm_P2M_GlobalTheory_FixInertUnram_mem_nonunits_iff__b40c3b01846c
-- name    : P2M_GlobalTheory_FixInertUnram_mem_nonunits_iff__b40c3b01846c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:32:19.516166+00:00
-- url     : https://prove2.me/theorems/506c8722-f34f-5eec-9f48-fb157ab4ac56
-- title:
--   P2 M Global Theory Fix Inert Unram mem nonunits iff  b40c3b01846c: P2 M Global Theory Fix Inert Unram mem nonunits iff  b40c3b01846c
-- statement:
--   The P2 M Global Theory Fix Inert Unram mem nonunits iff  b40c3b01846c construction uses the P2 M Global Theory Fix Inert Unram mem nonunits iff  b40c3b01846c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaFixedFieldMaximalIdealDvdUniformizer.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaFixedFieldMaximalIdealDvdUniformizer.lean#L16-L22

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_f5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertiaElementRestrictingToFiniteGaloisStatement
import Definitions.hex_7e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaFixedPosValuationDvdUniformiserStatement
import Definitions.hex_61.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaFixedFieldMaximalIdealDvdUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.FixInertUnram

theorem P2M_GlobalTheory_FixInertUnram_mem_nonunits_iff__b40c3b01846c {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    x ∈ A.nonunits ↔ x = 0 ∨ x⁻¹ ∉ A := by sorry

alias «GlobalTheory».«FixInertUnram».«mem_nonunits_iff'» := P2M_GlobalTheory_FixInertUnram_mem_nonunits_iff__b40c3b01846c
