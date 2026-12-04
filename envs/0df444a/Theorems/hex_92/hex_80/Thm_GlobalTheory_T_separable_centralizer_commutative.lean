-- Prove2me | Theorems.hex_92.hex_80.Thm_GlobalTheory_T_separable_centralizer_commutative
-- name    : GlobalTheory.T.separable_centralizer_commutative
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:59:40.729863+00:00
-- url     : https://prove2.me/theorems/92805b5c-976b-583c-b533-013ffcd081de
-- title:
--   T: separable centralizer commutative
-- statement:
--   The T construction uses the separable centralizer commutative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparableCentralizerCommutativeStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparableCentralizerCommutativeStatement.lean#L8-L11

import Mathlib
import Definitions.hex_5e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCentralizerCommutative
import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCentralizerCommutativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.separable_centralizer_commutative : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K → ∀ (n r : ℕ), 0 < r →
    ∀ N : GL (Fin n) (GlobalTheory.LKRes.KQ p K r), N.val.charpoly.Separable →
    ∀ a ∈ Subgroup.centralizer {N}, ∀ b ∈ Subgroup.centralizer {N}, a * b = b * a := by sorry
