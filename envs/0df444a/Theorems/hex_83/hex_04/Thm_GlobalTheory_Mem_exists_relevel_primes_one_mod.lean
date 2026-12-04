-- Prove2me | Theorems.hex_83.hex_04.Thm_GlobalTheory_Mem_exists_relevel_primes_one_mod
-- name    : GlobalTheory.Mem.exists_relevel_primes_one_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:07:38.095808+00:00
-- url     : https://prove2.me/theorems/830431ef-1f71-5cf9-9947-f51885f4d027
-- title:
--   Mem: exists relevel primes one mod
-- statement:
--   The Mem construction uses the exists relevel primes one mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHostCongruencePrimes.lean#L16-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHostCongruencePrimes.lean#L16-L102

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModulusBbDisjoint
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelevelCoprimeOfModOne
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNonnegOfImagQuadratic
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHostCongruencePrimes
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem

theorem GlobalTheory.Mem.exists_relevel_primes_one_mod (R : Ranks) (H₀ : Host R) (N : ℕ) : ∃ H : Host R, H.toHostAx = H₀.toHostAx ∧ H.splitBound = H₀.splitBound ∧ H.ccK = ⊤ ∧ H.TT = H₀.TT ∧ (∀ k, H.g k % (H.QS * H.q * H.d) = 1) ∧ Disjoint (Formalism.CyclotomicNorms.BB R.r (H.g 0)) (Formalism.CyclotomicNorms.BB R.r (H.g 1)) ∧ (∀ p ∈ H.levelPrimes, p.Prime ∧ p % (H.QS * H.q * H.d) = 1) ∧ (∀ k, N < H.g k) ∧ (∀ k, ∃ π : 𝓞 H.E, (π : H.E) ∈ H.K ∧ (π : H.E) * H.conj (π : H.E) = (H.g k : H.E) ∧ ((H.QS * H.q * H.d : ℕ) : 𝓞 H.E) ∣ π - 1) ∧ H.pde % (H.QS * H.q * H.d) = 1 ∧ H.pde' % (H.QS * H.q * H.d) = 1 := by sorry
