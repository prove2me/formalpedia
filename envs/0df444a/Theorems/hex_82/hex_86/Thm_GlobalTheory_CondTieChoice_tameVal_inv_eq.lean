-- Prove2me | Theorems.hex_82.hex_86.Thm_GlobalTheory_CondTieChoice_tameVal_inv_eq
-- name    : GlobalTheory.CondTieChoice.tameVal_inv_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:40.713839+00:00
-- url     : https://prove2.me/theorems/828642a1-ca59-5722-9231-435b77be96f3
-- title:
--   Cond Tie Choice: tame Val inv eq
-- statement:
--   The Cond Tie Choice construction uses the tame Val inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValue.lean#L82-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValue.lean#L82-L99

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_3c.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.CondTieChoice
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}

theorem GlobalTheory.CondTieChoice.tameVal_inv_eq {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (l : ℕ)
    (φ : Formalism.MainNotions.BlochKatoReduction.Gen.GE N →* Rˣ) (A : ValuationSubring N.Om) :
    Formalism.MainNotions.BlochKatoReduction.Gen.tameVal l φ⁻¹ A = Formalism.MainNotions.BlochKatoReduction.Gen.tameVal l φ A := by sorry
