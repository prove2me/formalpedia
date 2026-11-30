-- Prove2me | Theorems.hex_da.hex_3f.Thm_GlobalTheory_T_prime_pow_smul_connection_series_term_mem_lattice
-- name    : GlobalTheory.T.prime_pow_smul_connection_series_term_mem_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:25:42.631056+00:00
-- url     : https://prove2.me/theorems/da3fb97d-028b-53fd-8092-75da40275e5a
-- title:
--   T: prime pow smul connection series term mem lattice
-- statement:
--   The T construction uses the prime pow smul connection series term mem lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulConnectionSeriesTermMemLatticeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulConnectionSeriesTermMemLatticeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulConnectionSeriesTermMemLattice
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_61.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulConnectionSeriesTermMemLatticeStatement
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

theorem GlobalTheory.T.prime_pow_smul_connection_series_term_mem_lattice : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), ∀ (y₀ : Vec K a ι), 1 ≤ η → E K l e ^ η • y₀ ∈ D.M → ∀ n : ℕ, ∃ w ∈ D.MM, (l : K) ^ (H + 2 * η + n * (η - 1)) • (D.lphi ^ (n + 1)) (D.conn ((X : K⟦X⟧) ^ e • y₀)) = (X : K⟦X⟧) ^ (e * l ^ (n + 1)) • w := by sorry
