-- Prove2me | Theorems.hex_af.hex_a2.Thm_P2M_GlobalTheory_CatH_Mor___ev_10e580a6485c
-- name    : P2M_GlobalTheory_CatH_Mor___ev_10e580a6485c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:59:17.261487+00:00
-- url     : https://prove2.me/theorems/afa2ec3b-1113-536b-b663-984234ac0101
-- title:
--   P2 M Global Theory Cat H Mor   ev 10e580a6485c: P2 M Global Theory Cat H Mor   ev 10e580a6485c
-- statement:
--   The P2 M Global Theory Cat H Mor   ev 10e580a6485c construction uses the P2 M Global Theory Cat H Mor   ev 10e580a6485c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NegOnePowBoundaryTermsCancel.lean#L294-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NegOnePowBoundaryTermsCancel.lean#L294-L297

import Mathlib
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe v u v' u'
open GlobalTheory GlobalTheory.CatH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable {F : C ⥤ ModuleCat.{0} R}
open GlobalTheory.CatH.Mor
variable {R' : Type} [CommRing R'] {C' : Type u'} [Category.{v'} C'] {F' : C' ⥤ ModuleCat.{0} R'}
  {σ : R →+* R'}

theorem P2M_GlobalTheory_CatH_Mor___ev_10e580a6485c (M : Mor F F' σ) {n k : ℕ} (s : ComposableArrows C' k) (p : Fin (n + 1) → Fin (k + 1))
    (hp : Monotone p) (j : Fin (k + 1)) (h : p (Fin.last n) ≤ j) (x : Cn F n) :
    M.τ _ (ev (s ⋙ M.G) p hp j h x) = ev s p hp j h (M.pullC n x) := by sorry

alias «GlobalTheory».«CatH».«Mor».«τ_ev» := P2M_GlobalTheory_CatH_Mor___ev_10e580a6485c
