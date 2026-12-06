-- Prove2me | Theorems.hex_68.hex_26.Thm_ssc_d1_boolean_machine
-- name    : ssc_d1_boolean_machine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:19.00922+00:00
-- url     : https://prove2.me/theorems/6826af13-55d7-58bf-9856-f5ed1f551dd7
-- title:
--   The general contraction TM specializes to the Boolean backend on the same input tape
-- statement:
--   Given the general contraction TM and a uniform TM for the Boolean vertex predicates, the same contraction machine computes the Boolean residue with the same transition and tape-space bounds. The two encodings are identical on the specialization, so this implication incurs no input-conversion cost.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, applying the general machine to Boolean entries. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex

import Definitions.hex_2b.hex_2b.Def_SscBooleanLift

theorem ssc_d1_boolean_machine (density A b : ℕ) {q : ℕ} (evalM : Ssc.Machine q)
    (backend : Ssc.D1.Solver (density+1) A b (density+1) evalM)
    (evaluator : ∀ (s prec l r e : ℕ) (G : Ssc.Network l r e),
      Ssc.D1.Evaluates evalM A b (Ssc.D1.booleanLift s prec G) (Ssc.D1.booleanEntry s prec G)) :
    Ssc.TensorSolver density := by sorry
