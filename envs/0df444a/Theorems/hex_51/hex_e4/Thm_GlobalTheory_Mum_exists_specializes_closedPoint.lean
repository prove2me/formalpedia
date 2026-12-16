-- Prove2me | Theorems.hex_51.hex_e4.Thm_GlobalTheory_Mum_exists_specializes_closedPoint
-- name    : GlobalTheory.Mum.exists_specializes_closedPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:14:46.206594+00:00
-- url     : https://prove2.me/theorems/51e4a2d6-d184-518f-842e-cbb375adccca
-- title:
--   Mum: exists specializes closed Point
-- statement:
--   The Mum construction uses the exists specializes closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralSectionEverywhereOfClosedFibre.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralSectionEverywhereOfClosedFibre.lean#L27-L33

import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_48.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfIntegralAtFibreGenericPointStatement
import Definitions.hex_58.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSectionEverywhereOfClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_specializes_closedPoint {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] (M : Modif R)
    (y : M.S) : ∃ y₀, y ⤳ y₀ ∧ M.π y₀ = closedPoint R := by sorry
