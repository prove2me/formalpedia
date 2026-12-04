-- Prove2me | Theorems.hex_cf.hex_7d.Thm_P2M_GlobalTheory_Amb_polyCovered_pSpace__107517e263a2
-- name    : P2M_GlobalTheory_Amb_polyCovered_pSpace__107517e263a2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:44:57.88093+00:00
-- url     : https://prove2.me/theorems/cf7da9d7-16e8-5d68-bdbc-cbc368f72ccc
-- title:
--   P2 M Global Theory Amb poly Covered p Space  107517e263a2: P2 M Global Theory Amb poly Covered p Space  107517e263a2
-- statement:
--   The P2 M Global Theory Amb poly Covered p Space  107517e263a2 construction uses the P2 M Global Theory Amb poly Covered p Space  107517e263a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyCons.lean#L89-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyCons.lean#L89-L139

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_93.hex_4a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyCons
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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]

theorem P2M_GlobalTheory_Amb_polyCovered_pSpace__107517e263a2 [IsDomain k] (N : ℕ) : PolyCovered (PSpace.str k N) N := by sorry

alias «GlobalTheory».«Amb».«polyCovered_pSpace'» := P2M_GlobalTheory_Amb_polyCovered_pSpace__107517e263a2
