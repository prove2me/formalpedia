-- Prove2me | Theorems.hex_9e.hex_46.Thm_GlobalTheory_CNorm_exists_auxiliary_places_prime
-- name    : GlobalTheory.CNorm.exists_auxiliary_places_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:55:29.307994+00:00
-- url     : https://prove2.me/theorems/9e46e20e-7b37-5eb4-9957-a1047cd017c8
-- title:
--   CNorm: exists auxiliary places prime
-- statement:
--   The CNorm construction uses the exists auxiliary places prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemPowsSUnitsChooseT.lean#L40-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemPowsSUnitsChooseT.lean#L40-L104

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_26.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIndependentPrimeRelIndexSubgroups
import Definitions.hex_a9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPlacePowAndNotPowStatement
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqPowMulPthPowAdicCompletionUnitStatement
import Definitions.hex_ab.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowsSubgroupOfSelfSPow
import Definitions.hex_ff.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemPowsSUnitsChooseT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.exists_auxiliary_places_prime : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (ζ : F) (δ : Fˣ) (S : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → AdmP p F S → δ ∈ sUnits F S → (∀ r : F, r ^ p ≠ (δ : F)) → ∃ T : Finset (HeightOneSpectrum (𝓞 F)), Disjoint S T ∧ T.card + 1 = S.card + Fintype.card (InfinitePlace F) ∧ (∀ v ∈ T, ∃ r : v.adicCompletion F, r ^ p = algebraMap F (v.adicCompletion F) (δ : F)) ∧ ∀ v ∈ T, ∃ u ∈ sUnits F S, u ∉ powSub p (algebraMap F (v.adicCompletion F)) ∧ ∀ v' ∈ T, v' ≠ v → u ∈ powSub p (algebraMap F (v'.adicCompletion F)) := by sorry
