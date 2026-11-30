-- Prove2me | Theorems.hex_94.hex_e8.Thm_LateralTheory_E_LeafHIPf_step
-- name    : LateralTheory.E.LeafHIPf.step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:29:16.661259+00:00
-- url     : https://prove2.me/theorems/94e85bb4-8496-5d16-b0d2-58535922dd64
-- title:
--   Leaf HIPf: step
-- statement:
--   The Leaf HIPf construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean#L46-L62

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_09.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_LeafHIPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafHIPf

theorem LateralTheory.E.LeafHIPf.step {R : Type} [CommRing R] (F : Shv R) (X : Scheme.{0}) (A : Type) [CommRing A]
    (s : Spec (CommRingCat.of A) ⟶ X) (k : 𝔸(Fin 1; X) ⟶ X) (hk : k = 𝔸(Fin 1; X) ↘ X)
    (g : pullback k s ⟶ pullback (𝟙 X) s) (hg : g ≫ pullback.snd _ _ = pullback.snd _ _)
    (hC : Eqv R (spMap (Polynomial.C : A →+* Polynomial A)) F) : Eqv R (sch.map g) F := by sorry
