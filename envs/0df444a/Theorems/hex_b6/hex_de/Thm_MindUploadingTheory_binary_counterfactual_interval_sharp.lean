-- Prove2me | Theorems.hex_b6.hex_de.Thm_MindUploadingTheory_binary_counterfactual_interval_sharp
-- name    : MindUploadingTheory.binary_counterfactual_interval_sharp
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:09:42.049144+00:00
-- url     : https://prove2.me/theorems/b6de9202-5062-5318-a536-0add1a829d14
-- title:
--   Interventional marginals leave a sharp interval for individual disagreement
-- statement:
--   Even with both binary interventional marginals known exactly, individual disagreement can take every value between |a-b| and min(a+b,2-a-b), including all degenerate boundary cases.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, selected explicit finite-model extension, 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The proposal specifies the exact hypotheses and does not claim to settle the broader biological question.

import Definitions.hex_60.hex_0d.Def_MUT_BinaryCausalModels
open scoped BigOperators

namespace MindUploadingTheory

theorem binary_counterfactual_interval_sharp (a b r : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (∃ q : (Bool × Bool) → ℝ,
      IsFiniteLaw q ∧ (∑ y : Bool, q (true,y)) = a ∧
      (∑ y : Bool, q (y,true)) = b ∧ counterfactualDisagreement q = r)
    ↔ |a-b| ≤ r ∧ r ≤ min (a+b) (2-a-b) := by sorry

end MindUploadingTheory
