-- Prove2me | Theorems.hex_65.hex_a4.Thm_GlobalTheory_LatConjOne_isLatSum_iff
-- name    : GlobalTheory.LatConjOne.isLatSum_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:38:49.608485+00:00
-- url     : https://prove2.me/theorems/65a40e41-c16d-530b-88b2-fe8f266c3031
-- title:
--   Lat Conj One: is Lat Sum iff
-- statement:
--   The Lat Conj One construction uses the is Lat Sum iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordInEqOfJet.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordInEqOfJet.lean#L57-L64

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_71.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordInEqOfJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD cWt risingFactor DerivFormula)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt upIdele IsLatOf)
open GlobalTheory.ToricTransport (coordIn)
open scoped Classical
open GlobalTheory GlobalTheory.LatConjOne

theorem GlobalTheory.LatConjOne.isLatSum_iff {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] (φ φ' : I → E →+* ℂ) (π : I ≃ I)
    (hπ : ∀ i, φ' i = φ (π i)) (κ κ' : I → ℕ) (hκ : ∀ i, κ' (π i) = κ i) (k : ℕ) (L : Set E) (S : ℂ → ℂ) :
    IsLatSum φ' k κ L S ↔ IsLatSum φ k κ' L S := by sorry
