-- Prove2me | Theorems.hex_88.hex_6d.Thm_PositivityTheory_UnitarySelfGeneration_GMon_spread
-- name    : PositivityTheory.UnitarySelfGeneration.GMon.spread
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:41:44.120621+00:00
-- url     : https://prove2.me/theorems/886d7387-706d-4dee-8d66-fd16b91a07c4
-- title:
--   GMon: spread
-- statement:
--   The GMon construction uses the spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GMonomial.lean#L94-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GMonomial.lean#L94-L178

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open Metric Filter Topology Set
open PositivityTheory.UnitarySelfGeneration.GMon
variable {e : ℕ}

theorem PositivityTheory.UnitarySelfGeneration.GMon.spread {G : (Fin e → ℂ) → ℂ} {r : ℝ} (S : Finset (Fin e)) (i : Fin e) (hG : AnalyticOnNhd ℂ G (ball 0 r))
    (hne : ∀ z ∈ ball (0 : Fin e → ℂ) r, z i ≠ 0 → (∀ j ∈ S, j ≠ i → z j ≠ 0) → G z ≠ 0)
    {b : Fin e → ℂ} (hb : b ∈ ball (0 : Fin e → ℂ) r) (hbS : ∀ j ∈ S, j ≠ i → b j ≠ 0) (hb0 : G b = 0) :
    ∀ z ∈ ball (0 : Fin e → ℂ) r, z i = 0 → G z = 0 := by sorry
