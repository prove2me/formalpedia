-- Prove2me | Theorems.hex_89.hex_a2.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_mapSum_mulVec
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.mapSum_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:30.213981+00:00
-- url     : https://prove2.me/theorems/89a26b37-b1f9-50c7-a2df-9eac4c529cbd
-- title:
--   Congruence Modules: map Sum mul Vec
-- statement:
--   The Congruence Modules construction uses the map Sum mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L62-L69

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

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.mapSum_mulVec {n m : ℕ} (c : Fin m → N.O i) (M : Fin m → Matrix (Fin n) (Fin n) (N.O i))
    (v : Fin n → KK N i) :
    ((∑ k, c k • M k).map (toK N i)).mulVec v = ∑ k, toK N i (c k) • ((M k).map (toK N i)).mulVec v := by sorry
