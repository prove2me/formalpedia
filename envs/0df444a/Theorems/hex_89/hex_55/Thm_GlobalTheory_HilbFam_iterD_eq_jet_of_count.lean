-- Prove2me | Theorems.hex_89.hex_55.Thm_GlobalTheory_HilbFam_iterD_eq_jet_of_count
-- name    : GlobalTheory.HilbFam.iterD_eq_jet_of_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:25:18.495706+00:00
-- url     : https://prove2.me/theorems/89554cd0-f39d-55f3-8488-c57fc304c218
-- title:
--   Hilb Fam: iter D eq jet of count
-- statement:
--   The Hilb Fam construction uses the iter D eq jet of count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeEqHilbertEisensteinJet.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeEqHilbertEisensteinJet.lean#L21-L41

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_10.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHilbertEisensteinFourierCoeffFamilyStatement
import Definitions.hex_34.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIteratedDerivHilbertEisensteinSplitLatticeStatement
import Definitions.hex_ca.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitOfHilbertLatticeHasLevel
import Definitions.hex_a1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountWordWithLetterMultiplicities
import Definitions.hex_66.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeEqHilbertEisensteinJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open GlobalTheory GlobalTheory.HilbFam

theorem GlobalTheory.HilbFam.iterD_eq_jet_of_count : EisExp → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], 2 ≤ Module.finrank ℚ F → ∀ (s N : ℕ) (L : Lat F), 1 ≤ s → 0 < N → HasLevel N L → ∀ (τ c t : ℂ) (κ : Emb F → ℕ) (u : List (Emb F)), 0 < τ.im → (∀ i, u.count i = κ i) → iterD u (fun z ↦ (cK F (2 * s) : ℂ) * gval (2 * s) L (fun i ↦ τ + z i * (c * τ + t)) (fun i ↦ 1 + z i * c)) 0 = jet (2 * s) L κ τ c t := by sorry
