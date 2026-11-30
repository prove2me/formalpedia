-- Prove2me | Theorems.hex_b9.hex_c7.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_expS_zero__e35cae948079
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_expS_zero__e35cae948079
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:41:33.576145+00:00
-- url     : https://prove2.me/theorems/b9c7dc1b-f709-5258-88bb-0218c8da7e8c
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections exp S zero  e35cae948079: P2 M Reciprocity Theory Chart Restriction G Pullback Sections exp S zero  e35cae948079
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections exp S zero  e35cae948079 construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections exp S zero  e35cae948079 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/TaylorPSEqTay.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/TaylorPSEqTay.lean#L13-L21

import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_76.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_AnChart
import Definitions.hex_c1.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TaylorPSEqTay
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open scoped ContDiff

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_expS_zero__e35cae948079 (k : Type) [CommRing k] [Algebra ℚ k] {n d : ℕ} : FB.expS k (0 : PS k n d) = 1 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«expS_zero'» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_expS_zero__e35cae948079
