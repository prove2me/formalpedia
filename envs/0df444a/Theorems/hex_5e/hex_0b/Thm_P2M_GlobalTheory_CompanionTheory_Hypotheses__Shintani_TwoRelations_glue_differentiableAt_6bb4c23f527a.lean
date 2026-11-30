-- Prove2me | Theorems.hex_5e.hex_0b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_glue_differentiableAt_6bb4c23f527a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_glue_differentiableAt_6bb4c23f527a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:01.143116+00:00
-- url     : https://prove2.me/theorems/5e0b7d2f-0bc1-5f31-933e-bbf50698aa00
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations glue differentiable At 6bb4c23f527a: P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations glue differentiable A
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations glue differentiable At 6bb4c23f527a construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations glue differentiable At 6bb4c23f527a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L144-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L144-L161

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaMeromorphicFromTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.TwoRelations
open Filter Topology

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_glue_differentiableAt_6bb4c23f527a {E E' W W' : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hE' : Differentiable ℂ E') (hW : Differentiable ℂ W) (hW' : Differentiable ℂ W')
    (hcross : ∀ s, W s * E' s = W' s * E s) {s : ℂ} (hs : E s ≠ 0 ∨ E' s ≠ 0) :
    DifferentiableAt ℂ (fun t => if E t ≠ 0 then W t / E t else W' t / E' t) s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«TwoRelations».«glue_differentiableAt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_glue_differentiableAt_6bb4c23f527a
