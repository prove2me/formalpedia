-- Prove2me | Theorems.hex_60.hex_15.Thm_GlobalTheory_TamFourier_fourier_inversion_tamagawa
-- name    : GlobalTheory.TamFourier.fourier_inversion_tamagawa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:12:06.703467+00:00
-- url     : https://prove2.me/theorems/60153cf6-4c8b-5fa7-bd0b-51b930f8dadb
-- title:
--   Tam Fourier: fourier inversion tamagawa
-- statement:
--   The Tam Fourier construction uses the fourier inversion tamagawa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierInversionSchwartzAdelic.lean#L20-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierInversionSchwartzAdelic.lean#L20-L70

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_a4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPoissonSummationAnyHaar
import Definitions.hex_96.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversion
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelesHaarMeasureCovolumeOne
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_9f.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NullOfFiniteCurve
import Definitions.hex_b8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierMemSchwartzTotallyRealStatement
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamagawaAdelicHaarEqMapProductMeasureStatement
import Definitions.hex_4c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierInversionSchwartzAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit
noncomputable section
open GlobalTheory GlobalTheory.TamFourier

theorem GlobalTheory.TamFourier.fourier_inversion_tamagawa : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ (κ : Type) [Fintype κ], ∀ [MeasurableSpace (κ → AF F)] [BorelSpace (κ → AF F)] (μ : Measure (κ → AF F)), IsTamagawa F κ μ → ∀ Φ ∈ schA F κ, ∀ x, ∫ y, (∫ z, Φ z * ψ (z ⬝ᵥ y) ∂μ) * ψ (y ⬝ᵥ x) ∂μ = Φ (-x) := by sorry
