-- Prove2me | Theorems.hex_6f.hex_65.Thm_LateralTheory_E_EtStagePf_exists_model
-- name    : LateralTheory.E.EtStagePf.exists_model
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:11:46.696283+00:00
-- url     : https://prove2.me/theorems/6f650336-0b49-5213-9549-dd67017c7dd0
-- title:
--   Et Stage Pf: exists model
-- statement:
--   The Et Stage Pf construction uses the exists model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtStagePf.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtStagePf.lean#L12-L31

import Definitions.hex_27.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_SpreadOf
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.RingHom.Etale
import Definitions.hex_4e.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_EtStagePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.EtStagePf

theorem LateralTheory.E.EtStagePf.exists_model {A T : CommRingCat.{0}} (f : A ⟶ T) (hf : f.hom.Etale) :
    ∃ (A₀ B₀ : CommRingCat.{0}) (a : A₀ ⟶ A) (f₀ : A₀ ⟶ B₀) (b : B₀ ⟶ T),
      (Int.castRingHom A₀).FinitePresentation ∧ f₀.hom.Etale ∧ IsPushout a f₀ f b := by sorry
