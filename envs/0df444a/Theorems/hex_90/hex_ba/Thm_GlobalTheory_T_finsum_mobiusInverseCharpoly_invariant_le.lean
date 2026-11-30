-- Prove2me | Theorems.hex_90.hex_ba.Thm_GlobalTheory_T_finsum_mobiusInverseCharpoly_invariant_le
-- name    : GlobalTheory.T.finsum_mobiusInverseCharpoly_invariant_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T20:40:06.518943+00:00
-- url     : https://prove2.me/theorems/90ba64be-a5fc-4b6d-aaee-d5f1b9bf82bf
-- title:
--   T: finsum mobius Inverse Charpoly invariant le
-- statement:
--   The T construction uses the finsum mobius Inverse Charpoly invariant le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CharacterTheory/FinsumMobiusInverseCharpolyInvariantLeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CharacterTheory/FinsumMobiusInverseCharpolyInvariantLeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_05.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FinsumMobiusInverseCharpolyInvariantLe
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FinsumMobiusInverseCharpolyInvariantLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finsum_mobiusInverseCharpoly_invariant_le : ∀ (F : Type) [Field F] [Finite F] (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V] (s : F[X] → ℂ) (A : Submodule F V) (g : Module.End F V) (hg : ∀ x ∈ A, g x ∈ A), ∑ᶠ W : {W : Submodule F V // W ≤ A ∧ ∀ x ∈ W, g x ∈ W}, psi s W.1 (g.restrict W.2.2) = s (LinearMap.charpoly (g.restrict hg)) := by sorry
