-- Prove2me | Theorems.hex_58.hex_d9.Thm_GlobalTheory_T_phi_sub_sub_mem_xi_of_monodromy_eq
-- name    : GlobalTheory.T.phi_sub_sub_mem_xi_of_monodromy_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:19:04.204634+00:00
-- url     : https://prove2.me/theorems/58d97013-4e86-4039-ab53-686d99000e55
-- title:
--   T: phi sub sub mem xi of monodromy eq
-- statement:
--   The T construction uses the phi sub sub mem xi of monodromy eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiSubSubMemXiOfMonodromyEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiSubSubMemXiOfMonodromyEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiSubSubMemXiOfMonodromyEq
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_18.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiSubSubMemXiOfMonodromyEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.phi_sub_sub_mem_xi_of_monodromy_eq : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), ∀ y ∈ D.Y, ∀ σ : Vec K a ι, D.conn σ = D.zeta y → ∃ d : D.D, D.phi σ - σ - D.phi y = D.xi d := by sorry
