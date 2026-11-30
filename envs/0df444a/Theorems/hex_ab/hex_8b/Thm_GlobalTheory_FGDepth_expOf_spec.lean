-- Prove2me | Theorems.hex_ab.hex_8b.Thm_GlobalTheory_FGDepth_expOf_spec
-- name    : GlobalTheory.FGDepth.expOf_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:29:09.420812+00:00
-- url     : https://prove2.me/theorems/ab8b8208-90f9-44b3-b4c3-1e23c3fc8096
-- title:
--   FGDepth: exp Of spec
-- statement:
--   The FGDepth construction uses the exp Of spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsExpEqOfSubstLg.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsExpEqOfSubstLg.lean#L50-L53

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh
open GlobalTheory GlobalTheory.FGDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.FGDepth.expOf_spec {d : ℕ} (G : LogFGL v d) :
    IsExp G (expOf G) ∧ (∀ e, IsExp G e → e = expOf G) ∧
      ∀ a, subst G.lg (expOf G a) = (X a : MvPowerSeries (Fin d) C) := by sorry
