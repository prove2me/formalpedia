-- Prove2me | Theorems.hex_ca.hex_d7.Thm_GlobalTheory_SmoothAverage_kMean_smooth
-- name    : GlobalTheory.SmoothAverage.kMean_smooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:25.394123+00:00
-- url     : https://prove2.me/theorems/cad7bdca-d136-5138-bdef-dc3185a61c0d
-- title:
--   Smooth Average: k Mean smooth
-- statement:
--   The Smooth Average construction uses the k Mean smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableOfContinuous.lean#L255-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableOfContinuous.lean#L255-L266

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_50.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorWordActionContinuous
import Definitions.hex_e8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivedActionSmoothVectorRealLinear
import Definitions.hex_d3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormSumLieWordInner
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Definitions.hex_34.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfContinuous
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_81.hex_b2.Thm_GlobalTheory_UnitarySmVec_pr_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix GlobalTheory.SmVec GlobalTheory.SmVec.WordCont MeasureTheory Filter Asymptotics
open GlobalTheory.UnitarySmVec (pr pr_zero pr_succ pr_conj)
open scoped ContDiff InnerProductSpace Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR Formalism.IndefR.Mult GlobalTheory.Chain.IoLift

theorem GlobalTheory.SmoothAverage.kMean_smooth : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (τ : D.what₂.Tau) (e : Formalism.REAL.KG (M.ε τ) → ℂ), Continuous e → ∀ w ∈ M.sm τ, kMean M τ e w ∈ M.sm τ ∧ ∀ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ → (Continuous fun k : Formalism.REAL.KG (M.ε τ) => ℓ (M.σ τ (Formalism.REAL.toMK k) w)) ∧ ℓ (kMean M τ e w) = ∫ k, e k * ℓ (M.σ τ (Formalism.REAL.toMK k) w) ∂(Formalism.REAL.muK (M.ε τ)) := by sorry
