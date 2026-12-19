-- Prove2me | Theorems.hex_75.hex_21.Thm_GlobalTheory_HilbertThetaSeries_th_congr_one
-- name    : GlobalTheory.HilbertThetaSeries.th_congr_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T18:09:06.596425+00:00
-- url     : https://prove2.me/theorems/752109a1-4d44-5563-be8a-d78eb466e7bf
-- title:
--   Hilbert Theta Series: th congr one
-- statement:
--   The Hilbert Theta Series construction uses the th congr one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ThetaSeriesCongrOneModPOfIsometry.lean#L15-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ThetaSeriesCongrOneModPOfIsometry.lean#L15-L62

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_9f.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_QExpansionLinearCombination
import Definitions.hex_2d.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IntMatrixIsometryPrimeOrderLatticeStability
import Definitions.hex_e2.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_NormSumFreeOrbitsLeInvPrime
import Definitions.hex_9e.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_LatticePeriodicFunctionRangeFinite
import Definitions.hex_d7.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramQuadFormTotallyPositiveProperness
import Definitions.hex_1a.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ThetaSeriesHolomorphicQExpansionOfBoundedCoeff
import Definitions.hex_f8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ThetaSeriesCongrOneModPOfIsometry
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries

theorem GlobalTheory.HilbertThetaSeries.th_congr_one : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime] (ι : Qbar p ≃+* ℂ) (κ : Type) [Fintype κ] [DecidableEq κ] (G S : Matrix κ κ ℤ) (t : ℕ), LatD p G S t → ∀ Φ : (κ → F) → ℂ, Good ι S Φ → Small ι (p : ℝ)⁻¹ (th G Φ - 1) := by sorry
