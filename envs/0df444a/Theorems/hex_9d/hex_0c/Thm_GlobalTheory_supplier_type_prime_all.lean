-- Prove2me | Theorems.hex_9d.hex_0c.Thm_GlobalTheory_supplier_type_prime_all
-- name    : GlobalTheory.supplier_type_prime_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:15:21.195256+00:00
-- url     : https://prove2.me/theorems/9d0c8405-cdb6-59a3-b438-0513bcd64a77
-- title:
--   Global Theory: supplier type prime all
-- statement:
--   The Global Theory construction uses the supplier type prime all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LemmaOpenOfIntegrality.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LemmaOpenOfIntegrality.lean#L16-L17

import Mathlib
import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaOpenOfIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory

theorem GlobalTheory.supplier_type_prime_all : ∀ D : D7, TypePrimeCongruences.TypePrimeConclusionsOfHypotheses D := by sorry
