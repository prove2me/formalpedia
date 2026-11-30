-- Prove2me | Theorems.hex_78.hex_01.Thm_GlobalTheory_ConvDeriv_convolution_hasDerivAt
-- name    : GlobalTheory.ConvDeriv.convolution_hasDerivAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:35:13.073573+00:00
-- url     : https://prove2.me/theorems/78010dd9-10d5-5953-a0b9-c6425833bcde
-- title:
--   Conv Deriv: convolution has Deriv At
-- statement:
--   The Conv Deriv construction uses the convolution has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr.lean#L162-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr.lean#L162-L281

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopologyStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_c4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuousStatement
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
import Definitions.hex_f1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ConvDeriv

theorem GlobalTheory.ConvDeriv.convolution_hasDerivAt : ∀ (B : RowsAut) (A : (InfinitePlace B.I.F → Fin B.I.n → Fin B.I.n → ℂ) → ℂ) (χ : B.I.Gf → ℂ) (ψ : B.I.GA → ℂ) (E : gInf B), ContDiff ℝ ∞ A → HasCompactSupport A → Continuous χ → HasCompactSupport χ → (∀ y, ψ y = A (fun v i j => uMat (y.1 v) i j) * χ y.2) → Continuous ψ ∧ HasCompactSupport ψ ∧ ∃ ψ' : B.I.GA → ℂ, Continuous ψ' ∧ HasCompactSupport ψ' ∧ ∀ F : B.I.L2 B.μf B.fund, HasDerivAt (fun t : ℝ => B.R ((fun v => expU (t • E v)), 1) (∫ y, ψ y • B.R y F ∂(B.I.muA B.μf))) (∫ y, ψ' y • B.R y F ∂(B.I.muA B.μf)) 0 ∧ ∀ x : B.I.GA, HasDerivAt (fun t : ℝ => ∫ z, ψ ((x * ((fun v => expU (t • E v)), 1))⁻¹ * z) * B.I.ext F z ∂(B.I.muA B.μf)) (∫ z, ψ' (x⁻¹ * z) * B.I.ext F z ∂(B.I.muA B.μf)) 0 := by sorry
