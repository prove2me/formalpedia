-- Prove2me | Theorems.hex_92.hex_bb.Thm_GlobalTheory_UnitaryAvg_integral_eq_lin
-- name    : GlobalTheory.UnitaryAvg.integral_eq_lin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:48:55.748952+00:00
-- url     : https://prove2.me/theorems/92bb79ae-1796-5ac8-9dd4-2c5e40b75d22
-- title:
--   Unitary Avg: integral eq lin
-- statement:
--   The Unitary Avg construction uses the integral eq lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAverageKillsFockComplementRelInvariants.lean#L175-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAverageKillsFockComplementRelInvariants.lean#L175-L199

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_67.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitaryStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
variable {ι : Type} [Fintype ι] {K : Type} [Group K] [MeasurableSpace K] {a d : ℕ}

theorem GlobalTheory.UnitaryAvg.integral_eq_lin (ν : Measure K) [IsProbabilityMeasure ν] (n : ι → ℕ)
    (ρ : K →* (ι → Matrix.unitaryGroup (Fin a) ℂ))
    (hρ : ∀ τ i j, Measurable fun g => (ρ g τ : Matrix (Fin a) (Fin a) ℂ) i j) (P : Pol ι d a)
    (S : Finset (Var ι d a →₀ ℕ)) (hS : ∀ u, (colSub u P).support ⊆ S) (ℓ : Pol ι d a →ₗ[ℂ] ℂ) :
    ∫ g, cc n ρ g * ℓ (colSub (Mg ρ g) P) ∂ν =
      ℓ (∑ m ∈ S, monomial m (∫ g, cc n ρ g * coeff m (colSub (Mg ρ g) P) ∂ν)) := by sorry
