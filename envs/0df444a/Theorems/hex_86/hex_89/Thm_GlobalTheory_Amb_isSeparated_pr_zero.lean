-- Prove2me | Theorems.hex_86.hex_89.Thm_GlobalTheory_Amb_isSeparated_pr_zero
-- name    : GlobalTheory.Amb.isSeparated_pr_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T23:27:09.866027+00:00
-- url     : https://prove2.me/theorems/8689a893-4aa7-5454-9c24-00bf145bf793
-- title:
--   Amb: is Separated pr zero
-- statement:
--   The Amb construction uses the is Separated pr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/ExtLBAmb.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/ExtLBAmb.lean#L16-L21

import Mathlib
import Definitions.hex_ca.hex_2d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExistsTwistMap
import Definitions.hex_be.hex_b4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_IsClosedImmersionLift
import Definitions.hex_1d.hex_23.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExtLBAmb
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
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.Amb

theorem GlobalTheory.Amb.isSeparated_pr_zero (k : Type) [CommRing k] (m : ℕ) (n : Fin (m + 1) → ℕ) :
    IsSeparated (pr k m n 0) := by sorry
