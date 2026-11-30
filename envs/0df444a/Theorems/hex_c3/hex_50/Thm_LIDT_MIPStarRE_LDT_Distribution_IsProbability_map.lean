-- Prove2me | Theorems.hex_c3.hex_50.Thm_LIDT_MIPStarRE_LDT_Distribution_IsProbability_map
-- name    : LIDT.MIPStarRE.LDT.Distribution.IsProbability.map
-- status  : Proved
-- author  : @Dengnifer
-- created : 2026-10-27T13:41:05.185989+00:00
-- url     : https://prove2.me/theorems/c3502d14-6398-4c97-b792-ad210616031d
-- title:
--   Map
-- statement:
--   **Push-forwards preserve the probability invariant.** Let $\mathcal D$ be a probability distribution on $\alpha$ and let $e:\alpha\to\beta$ be a map. Write $\mathcal D_e$ for its push-forward. Then $\mathcal D_e$ is again a probability distribution:
--
--   $$
--   \operatorname{IsProbability}(\mathcal D_e).
--   $$
--
--   This packages total-mass preservation for use when passing from a question distribution to its image.
--
--   Formalization credit: Sirui Lu, Ruixuan Deng, Yanqiao Zhu, and Zhengfeng Ji (arXiv:2609.19814). Mathematical source: Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, and Henry Yuen (arXiv:2009.12982).
--
--   **Formalization Note.** The source declaration is `MIPStarRE.LDT.Distribution.IsProbability.map`; its Lean statement gives the exact quantifier order and all boundary hypotheses.
-- source:
--   https://github.com/LionSR/MIPStarRE/blob/f382c801026f53a9efc260fdee707cb35e0adb15/MIPStarRE/LDT/Basic/Distribution.lean#L148-L152

import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_a0.hex_ba.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0f.hex_41.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_39.hex_05.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Mathlib

open LIDT
/-!
# Distribution infrastructure for the low individual degree test

Shared distribution definitions: finite-support weighted distributions,
a probability predicate, push-forward distributions, weighted-sum linear maps,
averaging, uniform distribution, and outcome summation.

Note: this module contributes declarations to the comparator statement closure
of `mainFormal`, which must elaborate in the same environment as the
Mathlib-only `Challenge.lean`.  Keep the full `import Mathlib`; do not narrow
it.  See `docs/comparator.md`, "Environment alignment".
-/

@[expose] public section

open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

open LIDT.MIPStarRE.LDT






open LIDT.MIPStarRE.LDT.Distribution.IsProbability

theorem LIDT.MIPStarRE.LDT.Distribution.IsProbability.map {α β : Type*} [DecidableEq β]
    {𝒟 : _root_.LIDT.MIPStarRE.LDT.Distribution α} (h𝒟 : 𝒟.IsProbability) (e : α → β) :
    (𝒟.map e).IsProbability := by sorry
