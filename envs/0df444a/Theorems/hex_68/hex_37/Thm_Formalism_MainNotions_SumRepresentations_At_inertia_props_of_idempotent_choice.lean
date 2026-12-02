-- Prove2me | Theorems.hex_68.hex_37.Thm_Formalism_MainNotions_SumRepresentations_At_inertia_props_of_idempotent_choice
-- name    : Formalism.MainNotions.SumRepresentations.At.inertia_props_of_idempotent_choice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:19:51.249834+00:00
-- url     : https://prove2.me/theorems/6837d9e5-5737-46a1-b026-27aadca84d1b
-- title:
--   At: inertia props of idempotent choice
-- statement:
--   The At construction uses the inertia props of idempotent choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumRepresentations.lean#L237-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumRepresentations.lean#L237-L241

import Definitions.hex_03.hex_bd.Def_Formalism_ConjugateSelfDual_StatementRest
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5d.hex_01.Def_ReciprocityTheory_GaloisValuations_SeparatedDvrSecondCohomologyMem
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.MainNotions.SumRepresentations.At
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem Formalism.MainNotions.SumRepresentations.At.inertia_props_of_idempotent_choice {i : N.Loc} {r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i))}
    {ρ : N.X i → (G H.E N.Om →* GL (Fin R.r) (N.O i))} {π : N.X i} {S : IdempotentChoiceData N i} (h : GoodCongruenceObjects N r ρ π S) :
    IdempotentChoiceProperties N r ρ π S := by sorry
