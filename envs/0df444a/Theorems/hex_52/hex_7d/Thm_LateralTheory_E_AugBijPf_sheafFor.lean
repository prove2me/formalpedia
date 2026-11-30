-- Prove2me | Theorems.hex_52.hex_7d.Thm_LateralTheory_E_AugBijPf_sheafFor
-- name    : LateralTheory.E.AugBijPf.sheafFor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:39.338673+00:00
-- url     : https://prove2.me/theorems/527d1985-0daa-5525-937c-c2f2044ea897
-- title:
--   Aug Bij Pf: sheaf For
-- statement:
--   The Aug Bij Pf construction uses the sheaf For property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L38-L45

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf

theorem LateralTheory.E.AugBijPf.sheafFor {R : Type} [CommRing R] (F : Shv R) {T : Scheme.{0}} {ι : Type} {V : ι → Scheme.{0}} (g : ∀ i, V i ⟶ T)
    (he : ∀ i, Etale (g i)) (hs : ∀ t : T, ∃ i, ∃ v : V i, (g i).base v = t) :
    (Presieve.ofArrows V g).IsSheafFor (F.obj ⋙ forget (ModuleCat.{1} (ULift.{1} R))) := by sorry
