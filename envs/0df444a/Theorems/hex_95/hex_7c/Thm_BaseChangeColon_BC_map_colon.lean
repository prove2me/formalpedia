-- Prove2me | Theorems.hex_95.hex_7c.Thm_BaseChangeColon_BC_map_colon
-- name    : BaseChangeColon.BC.map_colon
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:58.931653+00:00
-- url     : https://prove2.me/theorems/957c8f09-cdf1-4d36-84c2-cd55d3e135fc
-- title:
--   BC: map colon
-- statement:
--   The BC construction uses the map colon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/FlatColon.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/FlatColon.lean#L42-L50

import Mathlib
import Definitions.hex_20.hex_79.Def_Development_WeilBound_CoreStatements_IdealCycleValues_FlatColon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.BC
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem BaseChangeColon.BC.map_colon {O O' σ : Type} [CommRing O] [CommRing O'] [Algebra O O'] [Module.Flat O O']
    (I : Ideal (MvPolynomial σ O)) (x : MvPolynomial σ O) :
    (I.map (MvPolynomial.map (algebraMap O O'))).colon {MvPolynomial.map (algebraMap O O') x} =
      (I.colon {x}).map (MvPolynomial.map (algebraMap O O')) := by sorry
