-- Prove2me | Theorems.hex_98.hex_dc.Thm_GlobalTheory_TameValChar_L_wildKill
-- name    : GlobalTheory.TameValChar.L_wildKill
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:40:11.861345+00:00
-- url     : https://prove2.me/theorems/98dcd462-2e3d-5b1e-b40d-b03b1e9d2304
-- title:
--   Tame Val Char: L wild Kill
-- statement:
--   The Tame Val Char construction uses the L wild Kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameValuesGaloisCharFormResidueUnitCharacter.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameValuesGaloisCharFormResidueUnitCharacter.lean#L21-L24

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_9d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenKerCharWildEqOneOfPowEqOneStatement
import Definitions.hex_36.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowJointStatement
import Definitions.hex_06.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaTameCharPrimitiveRootOfUniformizerRStatement
import Definitions.hex_d5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjInertiaTameCharOtherPlaceStatement
import Definitions.hex_10.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsZetaPowCloseToUnitZpowStatement
import Definitions.hex_e4.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameValuesGaloisCharFormResidueUnitCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TameValChar

theorem GlobalTheory.TameValChar.L_wildKill : ∀ {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {M : Type} [CommGroup M] (φ : Formalism.ConjugateSelfDual.G E Ω →* M) (P : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (m : ℕ),
    Formalism.ConjugateSelfDual.IsPlaceOver A P → IsOpen (φ.ker : Set (Formalism.ConjugateSelfDual.G E Ω)) → ((m : ℕ) : 𝓞 E) ∉ P.asIdeal →
    ∀ τ : Formalism.ConjugateSelfDual.G E Ω, (∀ y : Ω, y ≠ 0 → A.valuation (τ y / y - 1) < 1) → (∃ N : ℕ, φ τ ^ (m ^ N) = 1) → φ τ = 1 := by sorry
