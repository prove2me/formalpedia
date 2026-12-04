-- Prove2me | Theorems.hex_5d.hex_5e.Thm_GlobalTheory_CatH_Mor_pull_cup
-- name    : GlobalTheory.CatH.Mor.pull_cup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:14:46.795319+00:00
-- url     : https://prove2.me/theorems/5d5e36a0-1c63-51bd-981f-615b2d86d1cc
-- title:
--   Mor: pull cup
-- statement:
--   The Mor construction uses the pull cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NegOnePowBoundaryTermsCancel.lean#L306-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NegOnePowBoundaryTermsCancel.lean#L306-L311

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

theorem GlobalTheory.CatH.Mor.pull_cup (M : Mor F F' σ) {μ : Mult F} {μ' : Mult F'} (hM : M.IsMult μ μ') {m n k : ℕ}
    (h : m + n = k) (x : H F m) (y : H F n) :
    M.pull k (cup μ h x y) = cup μ' h (M.pull m x) (M.pull n y) := by sorry
