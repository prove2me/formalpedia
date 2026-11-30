-- Prove2me | Theorems.hex_6e.hex_e6.Thm_GlobalTheory_T_mem_phiModuleLattice_of_adic_series_prime_pow_terms
-- name    : GlobalTheory.T.mem_phiModuleLattice_of_adic_series_prime_pow_terms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:53:34.725978+00:00
-- url     : https://prove2.me/theorems/6ee6ece4-3842-4e06-a046-1fdb085b3fd6
-- title:
--   T: mem phi Module Lattice of adic series prime pow terms
-- statement:
--   The T construction uses the mem phi Module Lattice of adic series prime pow terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPhiModuleLatticeOfAdicSeriesPrimePowTermsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPhiModuleLatticeOfAdicSeriesPrimePowTermsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPhiModuleLatticeOfAdicSeriesPrimePowTerms
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_ba.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPhiModuleLatticeOfAdicSeriesPrimePowTermsStatement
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

theorem GlobalTheory.T.mem_phiModuleLattice_of_adic_series_prime_pow_terms : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] (P : PhiMod O K l e a ι), ∀ (w : Vec K a ι) (t : ℕ → Vec K a ι), (∀ n, ∃ v ∈ P.MM, t n = (l : K) ^ n • v) → (∀ m, w - ∑ n ∈ Finset.range m, t n ∈ uPow K a ι m) → w ∈ P.MM := by sorry
