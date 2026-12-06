-- Prove2me | Theorems.hex_6e.hex_a6.Thm_GlobalTheory_TwRing_vals_zero
-- name    : GlobalTheory.TwRing.vals_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:45:00.156353+00:00
-- url     : https://prove2.me/theorems/6ea6685e-a01b-59d6-8681-97b73fb13cbf
-- title:
--   Tw Ring: vals zero
-- statement:
--   The Tw Ring construction uses the vals zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistRingsCharactersClassGroups.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistRingsCharactersClassGroups.lean#L141-L148

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_3b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmConjugationOmega
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_65.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCyclotomicUnramifiedCompletedIntegersStatement
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPadicAlgClPadicComplexEqComplexStatement
import Definitions.hex_43.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingEquivAlgClosedOverNumberFieldCompEqStatement
import Definitions.hex_3d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOneStatement
import Definitions.hex_d3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaximalIdealIffNormLtOneStatement
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingEquivFinExtIntegersPadicIntOfStatement
import Definitions.hex_ff.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersToCompletedUnramifiedCompositumStatement
import Definitions.hex_eb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePrimitiveRootStatement
import Definitions.hex_59.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiserStatement
import Definitions.hex_26.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaTildeIsUnitArgAtCmTypePlacesStatement
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockValAeStatement
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientFieldLowerBoundsStatement
import Definitions.hex_de.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistRingsCharactersClassGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TwRing
open GlobalTheory.GalChar Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal

theorem GlobalTheory.TwRing.vals_zero {E : Type} [Field E] [NumberField E] {K : Type} [Field K] (ε : K →+* ℂ) (χ : HChar E)
    (hv : χ.ValuesIn 0 ε) (χH : Formalism.L2.NC.HC E) (hH : χH.χ = (χ : Ideles E →* ℂˣ)) :
    ∀ᶠ v in Filter.cofinite, χH.At v (((χ.val v : ℂˣ) : ℂ) * (Real.sqrt (normV v) : ℂ) ^ (0 : ℤ)) ∧
      ∃ y : K, ε y = ((χ.val v : ℂˣ) : ℂ)⁻¹ := by sorry
