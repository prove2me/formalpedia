-- Prove2me | Theorems.hex_83.hex_39.Thm_OAI_RVM_global_classical_of_uniform_prefix_momentum
-- name    : OAI.RVM.global_classical_of_uniform_prefix_momentum
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T10:26:16.151842+00:00
-- url     : https://prove2.me/theorems/833975f8-146a-4c8c-9245-5e71c96e1583
-- title:
--   OAI.RVM.global_classical_of_uniform_prefix_momentum: intermediate lemma from OpenAI, Global classical solutions of the three-dimensional relativistic Vlasov–Maxwell system (result family 362)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.RVM.global_classical_solution`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Global classical solutions of the three-dimensional relativistic Vlasov–Maxwell system (result family 362)*, OpenAI Math Release, September 23, 2026, result family 362, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.RVM.global_classical_of_uniform_prefix_momentum` of [lean/OAI/Analysis/VlasovMaxwell/Continuation/GlobalContinuation.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/VlasovMaxwell/Continuation/GlobalContinuation.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.RVM`, with `open Set Filter Metric MeasureTheory`, `open scoped Topology ContDiff`):
--
--   ```lean
--   theorem global_classical_of_uniform_prefix_momentum {d : Datum} (hd : Admissible d)
--       (hMom : ∀ H : ℝ, 0 ≤ H → ∃ P : ℝ, ∀ U : ℝ, 0<U → U ≤ H → ∀ s : Solution,
--         BoundedClassicalPrefix d s U →
--         ∀ t∈Icc (0:ℝ) U, ∀ x v, P<‖v‖ → s.f (t,x,v)=0) :
--       ∃ s : Solution, Classical d s ∧ SmoothOnFiniteHorizons s ∧
--         ∀ s' : Solution, Classical d s' → SameNonnegativeTime s s'
--   ```
--
--   **Definitions.** The statement is written with `OAI.RVM.BoundedClassicalPrefix` (definitions bundle `OAIQ073V000` of this split); `OAI.RVM.Admissible`, `OAI.RVM.Classical`, `OAI.RVM.Datum`, `OAI.RVM.Phase`, `OAI.RVM.SameNonnegativeTime`, `OAI.RVM.SmoothOnFiniteHorizons`, `OAI.RVM.Solution` and `OAI.RVM.Vec` (the published bundle `Def_VlasovMaxwell`).
--
--   **Used by.** The proof of `OAI.RVM.global_classical_solution` of this split imports it.
-- source:
--   OpenAI, Global classical solutions of the three-dimensional relativistic Vlasov–Maxwell system (result family 362), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 362; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Global-classical-solutions-of-the-three-dimensional-relativistic-Vlasov-Maxwell-system-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/VlasovMaxwell/Continuation/GlobalContinuation.lean (declaration OAI.RVM.global_classical_of_uniform_prefix_momentum)

import Mathlib
import Definitions.hex_31.hex_a3.Def_VlasovMaxwell
import Definitions.hex_49.hex_90.Def_OAIQ073V000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

theorem global_classical_of_uniform_prefix_momentum {d : Datum} (hd : Admissible d)
    (hMom : ∀ H : ℝ, 0 ≤ H → ∃ P : ℝ, ∀ U : ℝ, 0<U → U ≤ H → ∀ s : Solution,
      BoundedClassicalPrefix d s U →
      ∀ t∈Icc (0:ℝ) U, ∀ x v, P<‖v‖ → s.f (t,x,v)=0) :
    ∃ s : Solution, Classical d s ∧ SmoothOnFiniteHorizons s ∧
      ∀ s' : Solution, Classical d s' → SameNonnegativeTime s s' := by
  sorry

end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

end

end OAI
end
