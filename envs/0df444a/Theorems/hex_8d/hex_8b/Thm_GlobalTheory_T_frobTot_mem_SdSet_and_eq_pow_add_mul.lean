-- Prove2me | Theorems.hex_8d.hex_8b.Thm_GlobalTheory_T_frobTot_mem_SdSet_and_eq_pow_add_mul
-- name    : GlobalTheory.T.frobTot_mem_SdSet_and_eq_pow_add_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:50.885169+00:00
-- url     : https://prove2.me/theorems/8d8baa04-e048-5d01-8438-181ed1649c17
-- title:
--   T: frob Tot mem Sd Set and eq pow add mul
-- statement:
--   The T construction uses the frob Tot mem Sd Set and eq pow add mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobSdCongrStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobSdCongrStatement.lean#L8-L9

import Mathlib
import Definitions.hex_86.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSdCongr
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_94.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSdCongrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobTot_mem_SdSet_and_eq_pow_add_mul : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∀ F ∈ SdSet t K e, (frobTot K a l) F ∈ SdSet t K e ∧ ∃ B ∈ SdSet t K e, (frobTot K a l) F = F ^ l + (l : ZMod a → K⟦X⟧) * B := by sorry
