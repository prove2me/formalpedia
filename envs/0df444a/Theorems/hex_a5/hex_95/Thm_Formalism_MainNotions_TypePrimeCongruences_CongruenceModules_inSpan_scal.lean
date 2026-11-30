-- Prove2me | Theorems.hex_a5.hex_95.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_inSpan_scal
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.inSpan_scal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:38:40.518898+00:00
-- url     : https://prove2.me/theorems/a5954cc7-fde1-468d-86cf-d2eeda091ea5
-- title:
--   Congruence Modules: in Span scal
-- statement:
--   The Congruence Modules construction uses the in Span scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L15-L19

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
  {X' : Type} (T' : Subalgebra (N.O i) (X' → N.O i)) (rep : X' → (GE N →* MatN N i))

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.inSpan_scal (f : X' → N.O i) (hf : f ∈ T') :
    InSpan N i T' rep (fun x' => f x' • (1 : MatN N i)) := by sorry
