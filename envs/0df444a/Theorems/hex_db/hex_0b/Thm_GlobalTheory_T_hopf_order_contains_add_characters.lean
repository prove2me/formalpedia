-- Prove2me | Theorems.hex_db.hex_0b.Thm_GlobalTheory_T_hopf_order_contains_add_characters
-- name    : GlobalTheory.T.hopf_order_contains_add_characters
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:27:07.823713+00:00
-- url     : https://prove2.me/theorems/db0b95ae-72aa-4201-81bf-da0cb1db2c39
-- title:
--   T: hopf order contains add characters
-- statement:
--   The T construction uses the hopf order contains add characters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsAddCharactersStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsAddCharactersStatement.lean#L9-L10

import Mathlib
import Definitions.hex_02.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsAddCharacters
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsAddCharactersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hopf_order_contains_add_characters : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], ∀ AA : HopfOrder (C := C) R N, ∀ ψ : AddChar N C, (fun x => ψ x) ∈ AA.carrier := by sorry
