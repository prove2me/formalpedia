-- Prove2me | Theorems.hex_b2.hex_6c.Thm_GlobalTheory_Pst_mulV_padic_smul
-- name    : GlobalTheory.Pst.mulV_padic_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:19:14.664698+00:00
-- url     : https://prove2.me/theorems/b26ce7c5-860e-5445-b90e-6627e9994c70
-- title:
--   Pst: mul V padic smul
-- statement:
--   The Pst construction uses the mul V padic smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemClosureMulVOfFinrankEq.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemClosureMulVOfFinrankEq.lean#L37-L46

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureMulVOfFinrankEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Pst.mulV_padic_smul (P : LocPrime l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
    (V : Type) [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
    (q : ℚ_[l]) (c : ↥(MaximalUnramifiedExtension l)) (x : V ⊗[ℚ_[l]] Bst P) :
    mulV P LL V (q • c) x = q • mulV P LL V c x := by sorry
