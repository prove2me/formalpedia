-- Prove2me | Theorems.hex_9a.hex_e8.Thm_GlobalTheory_T_exists_perfectPart_algHom_finiteAlgebra
-- name    : GlobalTheory.T.exists_perfectPart_algHom_finiteAlgebra
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:38:20.505855+00:00
-- url     : https://prove2.me/theorems/9ae8ec60-6044-507f-a099-17818919d14e
-- title:
--   T: exists perfect Part alg Hom finite Algebra
-- statement:
--   The T construction uses the exists perfect Part alg Hom finite Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPerfectPartAlgHomFiniteAlgebraStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPerfectPartAlgHomFiniteAlgebraStatement.lean#L8-L9

import Mathlib
import Definitions.hex_06.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectPartAlgHomFiniteAlgebra
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_07.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectPartAlgHomFiniteAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_perfectPart_algHom_finiteAlgebra : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A], ∃ π : A →ₐ[k] A, ((∀ a : A, IsNilpotent (a - π a)) ∧ ∀ a : A, ∃ b : A, π a = π b ^ p) := by sorry
