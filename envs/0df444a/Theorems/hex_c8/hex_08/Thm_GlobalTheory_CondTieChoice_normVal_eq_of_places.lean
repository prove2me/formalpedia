-- Prove2me | Theorems.hex_c8.hex_08.Thm_GlobalTheory_CondTieChoice_normVal_eq_of_places
-- name    : GlobalTheory.CondTieChoice.normVal_eq_of_places
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:46.896577+00:00
-- url     : https://prove2.me/theorems/c808c1d0-9787-53f5-bbc7-4565dba4bebb
-- title:
--   Cond Tie Choice: norm Val eq of places
-- statement:
--   The Cond Tie Choice construction uses the norm Val eq of places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValue.lean#L103-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValue.lean#L103-L187

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_3c.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.CondTieChoice.normVal_eq_of_places {LL : Type} [Field LL] (vw : AddValuation LL (WithTop ℤ))
    {R1 R2 : Type} [CommRing R1] [IsDomain R1] [IsDiscreteValuationRing R1]
    [CommRing R2] [IsDomain R2] [IsDiscreteValuationRing R2]
    (e1 : LL →+* FractionRing R1) (e2 : LL →+* FractionRing R2)
    (h1 : ∀ y, 0 ≤ vw y ↔ e1 y ∈ (algebraMap R1 (FractionRing R1)).range)
    (h2 : ∀ y, 0 ≤ vw y ↔ e2 y ∈ (algebraMap R2 (FractionRing R2)).range)
    (l : ℕ) (hl1 : ((l : ℕ) : R1) ∈ IsLocalRing.maximalIdeal R1) (hl2 : ((l : ℕ) : R2) ∈ IsLocalRing.maximalIdeal R2)
    (hl10 : ((l : ℕ) : R1) ≠ 0) (hl20 : ((l : ℕ) : R2) ≠ 0)
    (x : LL) (a : R1) (b : R2) (ha : e1 x = algebraMap R1 _ a) (hb : e2 x = algebraMap R2 _ b) :
    nval R1 l a = nval R2 l b := by sorry
