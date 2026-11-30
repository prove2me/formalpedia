-- Prove2me | Theorems.hex_6a.hex_07.Thm_GlobalTheory_pr_eq_pr_erase_add_rt
-- name    : GlobalTheory.pr_eq_pr_erase_add_rt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:18.643145+00:00
-- url     : https://prove2.me/theorems/6a07de1a-8b50-5246-99a4-ce6ed3fe6168
-- title:
--   Global Theory: pr eq pr erase add rt
-- statement:
--   The Global Theory construction uses the pr eq pr erase add rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProjectionEraseRootFormula.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProjectionEraseRootFormula.lean#L7-L46

import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_ab.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory

theorem GlobalTheory.pr_eq_pr_erase_add_rt : ∀ {k : ℕ} {T : Finset (SV k)} {u : SV k}, IsPar T → u ∈ T → ∀ x : A0 k,
    pr T x = pr (T.erase u) x + (⟪rt T u, x⟫_ℝ / ‖rt T u‖ ^ 2) • rt T u := by sorry
