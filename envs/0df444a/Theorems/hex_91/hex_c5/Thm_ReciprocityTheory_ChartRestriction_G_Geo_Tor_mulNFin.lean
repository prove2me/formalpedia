-- Prove2me | Theorems.hex_91.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mulNFin
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.mulNFin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:38.802292+00:00
-- url     : https://prove2.me/theorems/91c530d1-f12a-59b8-8c1b-e69e4c4773a7
-- title:
--   Tor: mul NFin
-- statement:
--   The Tor construction uses the mul NFin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/LevClauses.lean#L52-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/LevClauses.lean#L52-L91

import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} (Xo : Moduli D l)
set_option backward.isDefEq.respectTransparency false

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.mulNFin (hM : MulNSt) {N : ℕ} (hN : 1 ≤ N) :
    IsFinite (mulA Xo.univ.t.G N).left ∧ Flat (mulA Xo.univ.t.G N).left ∧ Surjective (mulA Xo.univ.t.G N).left := by sorry
