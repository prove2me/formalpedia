-- Prove2me | Theorems.hex_a2.hex_fd.Thm_P2M_GlobalTheory_Cut_Check_inR__one_98dd679c7b8e
-- name    : P2M_GlobalTheory_Cut_Check_inR__one_98dd679c7b8e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:01:55.313438+00:00
-- url     : https://prove2.me/theorems/a2fd72eb-3034-4f16-881d-4e0fc1cdcca9
-- title:
--   P2 M Global Theory Cut Check in R  one 98dd679c7b8e: P2 M Global Theory Cut Check in R  one 98dd679c7b8e
-- statement:
--   The P2 M Global Theory Cut Check in R  one 98dd679c7b8e construction uses the P2 M Global Theory Cut Check in R  one 98dd679c7b8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MatKOSmulOne.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MatKOSmulOne.lean#L94-L95

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Check
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (S : IdempotentChoiceData D.nd i) (Xs : Set (D.nd.X i))

theorem P2M_GlobalTheory_Cut_Check_inR__one_98dd679c7b8e : InR' D.nd r S 1 := by sorry

alias «GlobalTheory».«Cut».«Check».«inR'_one» := P2M_GlobalTheory_Cut_Check_inR__one_98dd679c7b8e
