-- Prove2me | Theorems.hex_9c.hex_3e.Thm_GlobalTheory_CondTieChoice_normVal_sub_one_le_zpow
-- name    : GlobalTheory.CondTieChoice.normVal_sub_one_le_zpow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:44.105474+00:00
-- url     : https://prove2.me/theorems/9c3e00fb-4e4d-5d3d-8c18-4212394f0591
-- title:
--   Cond Tie Choice: norm Val sub one le zpow
-- statement:
--   The Cond Tie Choice construction uses the norm Val sub one le zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValue.lean#L34-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValue.lean#L34-L57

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

theorem GlobalTheory.CondTieChoice.normVal_sub_one_le_zpow {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (l : ℕ) (u : Oˣ)
    (m : ℤ) (hm : u ^ m ≠ 1) :
    Formalism.MainNotions.BlochKatoReduction.Gen.nval O l ((u : O) - 1) ≤ Formalism.MainNotions.BlochKatoReduction.Gen.nval O l (((u ^ m : Oˣ) : O) - 1) := by sorry
