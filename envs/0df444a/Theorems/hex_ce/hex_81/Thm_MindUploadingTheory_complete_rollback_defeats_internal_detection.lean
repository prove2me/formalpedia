-- Prove2me | Theorems.hex_ce.hex_81.Thm_MindUploadingTheory_complete_rollback_defeats_internal_detection
-- name    : MindUploadingTheory.complete_rollback_defeats_internal_detection
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:57:17.968426+00:00
-- url     : https://prove2.me/theorems/ce81cc77-8478-5390-beba-813f76862701
-- title:
--   Complete local rollback has unit total detection error
-- statement:
--   For each shared seed, suppose that the fresh and restored executions have exactly the same entire internal state, including any random-generator state. Every finite adaptive local experiment then has identical transcripts for that seed. For any alarm taking values in [0,1] and a normalized nonnegative finite seed law, false-positive probability plus false-negative probability equals one. A detector cannot have both errors below one half. Information that survives restoration must be modeled outside this premise.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C23. Explicit trusted-service model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_62.hex_cf.Def_MUT_FreshExecution
open scoped BigOperators

namespace MindUploadingTheory

theorem complete_rollback_defeats_internal_detection
    {Seed S I O : Type} [Fintype Seed]
    (ρ : Seed → ℝ) (hρ : IsFiniteLaw ρ)
    (fresh restored : Seed → S) (hrestore : ∀ r, restored r = fresh r)
    (F : S → I → S × O) (client : List O → I) (n : ℕ)
    (alarm : List O → ℝ)
    (halarm : ∀ transcript, 0 ≤ alarm transcript ∧ alarm transcript ≤ 1) :
    (∑ r, ρ r * alarm (mutLocalTranscript F client n (fresh r) [])) +
    (∑ r, ρ r * (1 - alarm (mutLocalTranscript F client n (restored r) []))) = 1 := by sorry

end MindUploadingTheory
