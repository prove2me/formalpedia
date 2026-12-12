-- Prove2me | Theorems.hex_8c.hex_a9.Thm_GlobalTheory_Desc_UnionLocal_awayMap_notMem
-- name    : GlobalTheory.Desc.UnionLocal.awayMap_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:25:05.40439+00:00
-- url     : https://prove2.me/theorems/8ca9e0e4-6998-52aa-b150-e20f8b2f2e4e
-- title:
--   Union Local: away Map not Mem
-- statement:
--   The Union Local construction uses the away Map not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGroupRangeUnionClosedFibres.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGroupRangeUnionClosedFibres.lean#L18-L21

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_07.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSmoothGroupOverNbhdStatement
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemRange
import Definitions.hex_23.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpLawAndUnitAgreeOfOpenInDescentModelStatement
import Definitions.hex_c7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMemIdentityComponents
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianIdentityComponent
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGroupRangeUnionClosedFibres
import Theorems.hex_8d.hex_5a.Thm_GlobalTheory_Desc_ChartLaw_awayMap_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.UnionLocal

theorem GlobalTheory.Desc.UnionLocal.awayMap_notMem {R : Type} [CommRing R] (g : R) (w : Sp (Localization.Away g)) : g ∉ (awayMap g w).asIdeal := by sorry
