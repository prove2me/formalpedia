-- Prove2me | Theorems.hex_a0.hex_9b.Thm_GlobalTheory_InertDatumGiven_continuous_of_valued_eq
-- name    : GlobalTheory.InertDatumGiven.continuous_of_valued_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:47:20.781239+00:00
-- url     : https://prove2.me/theorems/a09bb4d0-8277-58fb-aa7d-68ea141ac40d
-- title:
--   Inert Datum Given: continuous of valued eq
-- statement:
--   The Inert Datum Given construction uses the continuous of valued eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInertDatumOfInvolutionUniformizer.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInertDatumOfInvolutionUniformizer.lean#L20-L28

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Definitions.hex_11.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedNonsplitExistsConjInvolutionUniformise
import Definitions.hex_e7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNonsplitPlaceWithInertDatum
import Definitions.hex_2d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInertDatumOfInvolutionUniformizer
import Theorems.hex_83.hex_51.Thm_GlobalTheory_InertCompletion_continuous_of_valued_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7a.hex_5f.Thm_GlobalTheory_Mem_Chr_continuous_of_valued_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertDatumGiven
open scoped TensorProduct

theorem GlobalTheory.InertDatumGiven.continuous_of_valued_eq {K : Type} [Field K] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    (s : K →+* K) (hs : ∀ x, Valued.v (s x) = Valued.v x) : Continuous s := by sorry
