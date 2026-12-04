-- Prove2me | Theorems.hex_6c.hex_62.Thm_GlobalTheory_CondTieChoice_normVal_le_tameVal
-- name    : GlobalTheory.CondTieChoice.normVal_le_tameVal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:46.74667+00:00
-- url     : https://prove2.me/theorems/6c62b4b8-8f54-5d8e-a3d7-87c73e924bc2
-- title:
--   Cond Tie Choice: norm Val le tame Val
-- statement:
--   The Cond Tie Choice construction uses the norm Val le tame Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValue.lean#L63-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValue.lean#L63-L80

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

theorem GlobalTheory.CondTieChoice.normVal_le_tameVal {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (l : ℕ)
    (φ : Formalism.MainNotions.BlochKatoReduction.Gen.GE N →* Rˣ) (A : ValuationSubring N.Om) (γ : Formalism.MainNotions.BlochKatoReduction.Gen.GE N)
    (hγ : γ ∈ Ine (F := D.host.E) A) (hcyc : ∀ σ ∈ Ine (F := D.host.E) A, ∃ m : ℤ, φ σ = φ γ ^ m) :
    Formalism.MainNotions.BlochKatoReduction.Gen.nval R l ((φ γ : R) - 1) ≤ Formalism.MainNotions.BlochKatoReduction.Gen.tameVal l φ A := by sorry
