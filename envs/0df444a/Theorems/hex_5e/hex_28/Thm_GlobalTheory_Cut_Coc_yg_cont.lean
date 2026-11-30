-- Prove2me | Theorems.hex_5e.hex_28.Thm_GlobalTheory_Cut_Coc_yg_cont
-- name    : GlobalTheory.Cut.Coc.yg_cont
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:39:04.25963+00:00
-- url     : https://prove2.me/theorems/5e288a94-7c1b-5821-81aa-f4d41ba17c5c
-- title:
--   Coc: yg cont
-- statement:
--   The Coc construction uses the yg cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteQuotientCocycleSpanRhoCharLeCocycles.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteQuotientCocycleSpanRhoCharLeCocycles.lean#L85-L92

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_5b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientCocycleSpanRhoCharLeCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Coc
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (S : IdempotentChoiceData D.nd i)

theorem GlobalTheory.Cut.Coc.yg_cont (hr : GoodR D.nd i r) : Continuous fun g => yg D.nd r S g := by sorry
