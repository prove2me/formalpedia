-- Prove2me | Theorems.hex_c3.hex_9a.Thm_P2M_GlobalTheory_PolyRealU_coord_star__3c45849f52ce
-- name    : P2M_GlobalTheory_PolyRealU_coord_star__3c45849f52ce
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:14:03.777828+00:00
-- url     : https://prove2.me/theorems/c39a0634-be52-5bea-a419-9a632edcf9d4
-- title:
--   P2 M Global Theory Poly Real U coord star  3c45849f52ce: P2 M Global Theory Poly Real U coord star  3c45849f52ce
-- statement:
--   The P2 M Global Theory Poly Real U coord star  3c45849f52ce construction uses the P2 M Global Theory Poly Real U coord star  3c45849f52ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClozelCohomology/ContinuousEntryPairings/UnitaryCoordinateAlgebraDense.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClozelCohomology/ContinuousEntryPairings/UnitaryCoordinateAlgebraDense.lean#L26-L28

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_ec.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoproductAdjoin
import Definitions.hex_dc.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ContinuousEntryPairings_UnitaryCoordinateAlgebraDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PolyRealU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
omit [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_PolyRealU_coord_star__3c45849f52ce (τ : E →+* ℂ) (z : Cinf E) : coord τ (star z) = star (coord τ z) := by sorry

alias «GlobalTheory».«PolyRealU».«coord_star'» := P2M_GlobalTheory_PolyRealU_coord_star__3c45849f52ce
