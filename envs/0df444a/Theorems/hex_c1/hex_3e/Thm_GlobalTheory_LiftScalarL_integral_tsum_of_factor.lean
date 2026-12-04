-- Prove2me | Theorems.hex_c1.hex_3e.Thm_GlobalTheory_LiftScalarL_integral_tsum_of_factor
-- name    : GlobalTheory.LiftScalarL.integral_tsum_of_factor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:46:31.367294+00:00
-- url     : https://prove2.me/theorems/c13e6756-334e-50bc-8005-ef6d95ed2e85
-- title:
--   Lift Scalar L: integral tsum of factor
-- statement:
--   The Lift Scalar L construction uses the integral tsum of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralTsumOfFactor.lean#L76-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralTsumOfFactor.lean#L76-L92

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyDefiniteMass
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockNormMinorProductDeltaAtEmbeddingPosStatement
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralTsumOfFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LiftScalarL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.LiftScalarL.integral_tsum_of_factor {ι X : Type} [Fintype ι] {E : ι → Type} [∀ ρ, MeasurableSpace (E ρ)] (m : ∀ ρ, Measure (E ρ))
    [∀ ρ, SigmaFinite (m ρ)] (Z : X → (∀ ρ, E ρ) → ℂ) (k : ∀ ρ, E ρ → ℂ) (δ : ι → ℝ)
    (hδ : ∀ ρ, ∫ b, ‖k ρ b‖ ^ 2 ∂(m ρ) = δ ρ) (a K cst : ℂ) (u : X → (∀ ρ, E ρ) → ℂ)
    (hZ : ∀ x b, Z x b = a * (∏ ρ, k ρ (b ρ)) * u x b)
    (hu : ∀ b, HasSum (fun x => u x b) (K * (cst * ∏ ρ, starRingEnd ℂ (k ρ (b ρ))))) :
    ∫ b, ∑' x, Z x b ∂(Measure.pi m) = a * (∏ ρ, (δ ρ : ℂ)) * K * cst := by sorry
