-- Prove2me | Theorems.hex_89.hex_55.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_supplier_of_choice_and_lemmas
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.supplier_of_choice_and_lemmas
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:34.355425+00:00
-- url     : https://prove2.me/theorems/8955e9d3-3110-5eb2-ad7a-0560e0a819f4
-- title:
--   Congruence Modules: supplier of choice and lemmas
-- statement:
--   The Congruence Modules construction uses the supplier of choice and lemmas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L441-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L441-L446

import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InSpanAdd
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TypePrimeCongruences Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Formalism.MainNotions
variable (D : D7)

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.supplier_of_choice_and_lemmas (hO : TypePrimeCongruences.TypePrimeWildIdempotentChoice D) (h : SupplierRemainingLemmas D) : TypePrimeCongruences.TypePrimeChoiceConclusions D := by sorry
