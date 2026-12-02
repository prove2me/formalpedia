-- Prove2me | Theorems.hex_67.hex_02.Thm_P2M_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_eel_inR__fffd1ccc443d
-- name    : P2M_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_eel_inR__fffd1ccc443d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:20:18.145658+00:00
-- url     : https://prove2.me/theorems/670265a7-39a8-5284-8ed4-ed03cf8d3fcc
-- title:
--   P2 M Formalism Main Notions Type Prime Congruences Congruence Modules eel in R  fffd1ccc443d: P2 M Formalism Main Notions Type Prime Congruences Congruence Modules eel in R  fffd1ccc443d
-- statement:
--   The P2 M Formalism Main Notions Type Prime Congruences Congruence Modules eel in R  fffd1ccc443d construction uses the P2 M Formalism Main Notions Type Prime Congruences Congruence Modules eel in R  fffd1ccc443d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L125-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L125-L160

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
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i)))
  (π : N.X i) (S : IdempotentChoiceData N i)

theorem P2M_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_eel_inR__fffd1ccc443d (hG : GoodCongruenceObjects N r ρ π S) : InR' N r S (Eel N S) := by sorry

alias «Formalism».«MainNotions».«TypePrimeCongruences».«CongruenceModules».«eel_inR'» := P2M_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_eel_inR__fffd1ccc443d
