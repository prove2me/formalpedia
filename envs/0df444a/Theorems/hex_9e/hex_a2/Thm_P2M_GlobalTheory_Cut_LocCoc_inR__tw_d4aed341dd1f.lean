-- Prove2me | Theorems.hex_9e.hex_a2.Thm_P2M_GlobalTheory_Cut_LocCoc_inR__tw_d4aed341dd1f
-- name    : P2M_GlobalTheory_Cut_LocCoc_inR__tw_d4aed341dd1f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:27.678875+00:00
-- url     : https://prove2.me/theorems/9ea2c806-3a1c-50b5-ad7c-34d9a69b8e13
-- title:
--   P2 M Global Theory Cut Loc Coc in R  tw d4aed341dd1f: P2 M Global Theory Cut Loc Coc in R  tw d4aed341dd1f
-- statement:
--   The P2 M Global Theory Cut Loc Coc in R  tw d4aed341dd1f construction uses the P2 M Global Theory Cut Loc Coc in R  tw d4aed341dd1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalisedGlobalCocyclesInLocalSpan.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalisedGlobalCocyclesInLocalSpan.lean#L98-L102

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

theorem P2M_GlobalTheory_Cut_LocCoc_inR__tw_d4aed341dd1f (γ : GE D.nd) : InR' D.nd r S fun x' => rTwO D.nd i r (S.p x') γ := by sorry

alias «GlobalTheory».«Cut».«LocCoc».«inR'_tw» := P2M_GlobalTheory_Cut_LocCoc_inR__tw_d4aed341dd1f
