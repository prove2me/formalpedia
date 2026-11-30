-- Prove2me | Theorems.hex_73.hex_fe.Thm_LateralTheory_E_ZCovPf_good_of_affine
-- name    : LateralTheory.E.ZCovPf.good_of_affine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:58.620168+00:00
-- url     : https://prove2.me/theorems/73fe09c7-bb4d-5af5-9e0e-a31a2bf65cf4
-- title:
--   ZCov Pf: good of affine
-- statement:
--   The ZCov Pf construction uses the good of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean#L19-L37

import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Definitions.hex_4d.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_ZCovPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineHighPf
open LateralTheory LateralTheory.E LateralTheory.E.ZCovPf
set_option linter.style.haveILetI false

theorem LateralTheory.E.ZCovPf.good_of_affine {A : Type} [CommRing A] {Z W : Scheme.{0}} (hZ : AICSch Z) (j : W ⟶ Z) [IsOpenImmersion j]
    [IsAffine W] (p : Z ⟶ Spec (CommRingCat.of A)) : Good (j ≫ p) := by sorry
