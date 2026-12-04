-- Prove2me | Theorems.hex_82.hex_18.Thm_GlobalTheory_ReducedUnion_isOpenImmersion_of_isImmersion_of_isOpen_range
-- name    : GlobalTheory.ReducedUnion.isOpenImmersion_of_isImmersion_of_isOpen_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:59.518536+00:00
-- url     : https://prove2.me/theorems/8218d22c-4606-53b8-ac5a-c028fce029a4
-- title:
--   Reduced Union: is Open Immersion of is Immersion of is Open range
-- statement:
--   The Reduced Union construction uses the is Open Immersion of is Immersion of is Open range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsClosedSubschemeOpenPieces.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsClosedSubschemeOpenPieces.lean#L10-L31

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_bc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClosedSubschemeOpenPieces
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ReducedUnion

theorem GlobalTheory.ReducedUnion.isOpenImmersion_of_isImmersion_of_isOpen_range {X Y : Scheme.{0}} (e : X ⟶ Y)
    [IsImmersion e] [IsReduced Y] (h : IsOpen (Set.range e)) : IsOpenImmersion e := by sorry
