-- Prove2me | Theorems.hex_7b.hex_59.Thm_GlobalTheory_T_exists_cyclic_generators_separable_min
-- name    : GlobalTheory.T.exists_cyclic_generators_separable_min
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:49:00.76712+00:00
-- url     : https://prove2.me/theorems/7b593b5f-01a9-5ad1-9bb9-47f9ff0b255b
-- title:
--   T: exists cyclic generators separable min
-- statement:
--   The T construction uses the exists cyclic generators separable min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCyclicGeneratorsSeparableMinStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCyclicGeneratorsSeparableMinStatement.lean#L8-L12

import Mathlib
import Definitions.hex_ae.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCyclicGeneratorsSeparableMin
import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_e7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCyclicGeneratorsSeparableMinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_cyclic_generators_separable_min : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (G : Type) [AddCommGroup G] [Module κ G]
    [FiniteDimensional κ G] (T : Module.End κ G) (h : κ[X]) (_ : h.Monic) (_ : h.Separable)
    (_ : aeval T h = 0) (N : ℕ) (_ : LinearMap.charpoly T = h ^ N),
    ∃ x : Fin N → G, ∀ v : G, ∃ p : Fin N → κ[X], v = ∑ j, aeval T (p j) (x j) := by sorry
