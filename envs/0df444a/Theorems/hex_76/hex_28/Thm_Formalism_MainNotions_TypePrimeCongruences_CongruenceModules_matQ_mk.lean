-- Prove2me | Theorems.hex_76.hex_28.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_matQ_mk
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.matQ_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:37:51.526703+00:00
-- url     : https://prove2.me/theorems/76289217-09f5-4fef-9d8c-807855465494
-- title:
--   Congruence Modules: mat Q mk
-- statement:
--   The Congruence Modules construction uses the mat Q mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L210-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L210-L211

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.matQ_mk (A : Matrix (Fin R.r) (Fin R.r) (N.O i)) (u : Fin R.r → KK N i) :
    matQ N A (Submodule.Quotient.mk u) = Submodule.Quotient.mk ((A.map (toK N i)).mulVec u) := by sorry
