-- Prove2me | Theorems.hex_d7.hex_ef.Thm_P2M_GlobalTheory_Cut_LocCoc_inR__one_263fbb61c692
-- name    : P2M_GlobalTheory_Cut_LocCoc_inR__one_263fbb61c692
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:11:51.865674+00:00
-- url     : https://prove2.me/theorems/d7efae21-3013-5c83-962f-e6479d5de7b3
-- title:
--   P2 M Global Theory Cut Loc Coc in R  one 263fbb61c692: P2 M Global Theory Cut Loc Coc in R  one 263fbb61c692
-- statement:
--   The P2 M Global Theory Cut Loc Coc in R  one 263fbb61c692 construction uses the P2 M Global Theory Cut Loc Coc in R  one 263fbb61c692 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalisedGlobalCocyclesInLocalSpan.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalisedGlobalCocyclesInLocalSpan.lean#L104-L107

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_d5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisedGlobalCocyclesInLocalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.LocCoc
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (S : IdempotentChoiceData D.nd i)

theorem P2M_GlobalTheory_Cut_LocCoc_inR__one_263fbb61c692 : InR' D.nd r S 1 := by sorry

alias «GlobalTheory».«Cut».«LocCoc».«inR'_one» := P2M_GlobalTheory_Cut_LocCoc_inR__one_263fbb61c692
