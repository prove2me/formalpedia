-- Prove2me | Theorems.hex_cc.hex_02.Thm_GlobalTheory_T_symmetricUnipotent_mem_of_flagCongruence_dual
-- name    : GlobalTheory.T.symmetricUnipotent_mem_of_flagCongruence_dual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:08:26.123367+00:00
-- url     : https://prove2.me/theorems/cc0278ec-06f6-50c7-b786-1154416a87c5
-- title:
--   T: symmetric Unipotent mem of flag Congruence dual
-- statement:
--   The T construction uses the symmetric Unipotent mem of flag Congruence dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymmetricUnipotentMemOfFlagCongruenceDualStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymmetricUnipotentMemOfFlagCongruenceDualStatement.lean#L7-L8

import Mathlib
import Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricUnipotentMemOfFlagCongruenceDual
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricUnipotentMemOfFlagCongruenceDualStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.symmetricUnipotent_mem_of_flagCongruence_dual : ∀ (K : Type) [CommRing K] (n ρ k : ℕ), n = 2 * ρ + k + 1 → ∀ M M' : GL (Fin n) K, (M' : Matrix (Fin n) (Fin n) K)ᵀ * flagGram K n ρ k * (M : Matrix (Fin n) (Fin n) K) = flagGram K n ρ k → FlagCond (fun c : K => c = 0) ρ k 1 (M : Matrix (Fin n) (Fin n) K) → FlagCond (fun c : K => c = 0) ρ k 0 (M' : Matrix (Fin n) (Fin n) K) → M ∈ unipSym K n ρ k := by sorry
