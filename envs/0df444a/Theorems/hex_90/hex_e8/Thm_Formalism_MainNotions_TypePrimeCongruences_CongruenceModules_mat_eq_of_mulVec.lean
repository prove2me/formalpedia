-- Prove2me | Theorems.hex_90.hex_e8.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_mat_eq_of_mulVec
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.mat_eq_of_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:04:28.684757+00:00
-- url     : https://prove2.me/theorems/90e8bf52-cf3e-4bd7-a226-1ecd466a7fea
-- title:
--   Congruence Modules: mat eq of mul Vec
-- statement:
--   The Congruence Modules construction uses the mat eq of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L56-L60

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

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.mat_eq_of_mulVec {n : ℕ} (A B : Matrix (Fin n) (Fin n) (N.O i))
    (h : ∀ v, (A.map (toK N i)).mulVec v = (B.map (toK N i)).mulVec v) : A = B := by sorry
