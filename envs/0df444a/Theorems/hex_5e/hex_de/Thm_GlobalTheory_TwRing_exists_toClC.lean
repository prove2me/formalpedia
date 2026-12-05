-- Prove2me | Theorems.hex_5e.hex_de.Thm_GlobalTheory_TwRing_exists_toClC
-- name    : GlobalTheory.TwRing.exists_toClC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:43:50.011665+00:00
-- url     : https://prove2.me/theorems/5ede7338-1563-5dc1-bcd1-04f84a827d8e
-- title:
--   Tw Ring: exists to Cl C
-- statement:
--   The Tw Ring construction uses the exists to Cl C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistRingsCharactersClassGroups.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistRingsCharactersClassGroups.lean#L89-L92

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cd.hex_31.Thm_GlobalTheory_HeightCounting_ToClC_exists_toClC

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

theorem GlobalTheory.TwRing.exists_toClC (l : ℕ) [Fact l.Prime] (K₀ L : Loc.FinExt l) :
    ∃ f : ↥(Loc.OL K₀) →+* ↥(clC l (Kt l K₀ L)),
      ∀ y, (f y : ℂ_[l]) = algebraMap (PadicAlgCl l) ℂ_[l] ((y : ↥K₀.1) : PadicAlgCl l) := by sorry
