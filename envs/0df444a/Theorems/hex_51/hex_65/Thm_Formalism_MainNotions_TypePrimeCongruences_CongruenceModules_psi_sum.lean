-- Prove2me | Theorems.hex_51.hex_65.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_psi_sum
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.psi_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:43:37.955918+00:00
-- url     : https://prove2.me/theorems/516587e9-7747-4e42-8f74-dd37e10a1860
-- title:
--   Congruence Modules: psi sum
-- statement:
--   The Congruence Modules construction uses the psi sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L74-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L74-L108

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
variable (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i)))
  (π : N.X i) (S : IdempotentChoiceData N i)

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.psi_sum (hG : GoodCongruenceObjects N r ρ π S) (m : ℕ) (f : Fin m → S.X' → N.O i) (g : Fin m → GE N)
    (hf : ∀ k, f k ∈ S.T') :
    S.ψρ (∑ k, fun x' => f k x' • rO N i r (S.p x') (g k)) = ∑ k, f k S.π' • rhoO N i ρ π (g k) ∧
    ∀ c : Fin R.t, S.ψχ c (∑ k, fun x' => f k x' • rO N i r (S.p x') (g k)) =
      ∑ k, f k S.π' * ((chiU N i ((c : ℕ) + 1) (g k) : (N.O i)ˣ) : N.O i) := by sorry
