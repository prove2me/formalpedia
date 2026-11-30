-- Prove2me | Theorems.hex_bb.hex_c6.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_psi_scal
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.psi_scal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:06:55.031873+00:00
-- url     : https://prove2.me/theorems/bbc6c44a-fe45-4709-98b4-926e6bb9604b
-- title:
--   Congruence Modules: psi scal
-- statement:
--   The Congruence Modules construction uses the psi scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L191-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L191-L202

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

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.psi_scal (hG : GoodCongruenceObjects N r ρ π S) (f : S.X' → N.O i) (hf : f ∈ S.T') :
    S.ψρ (fun x' => f x' • (1 : MatN N i)) = f S.π' • 1 ∧
    ∀ c : Fin R.t, S.ψχ c (fun x' => f x' • (1 : MatN N i)) = f S.π' := by sorry
