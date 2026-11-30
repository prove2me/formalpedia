-- Prove2me | Theorems.hex_81.hex_8c.Thm_LateralTheory_E_LeafSqPf_sq_comm
-- name    : LateralTheory.E.LeafSqPf.sq_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:57.170281+00:00
-- url     : https://prove2.me/theorems/818ceaff-1ee0-5256-82ea-6ec2195e9016
-- title:
--   Leaf Sq Pf: sq comm
-- statement:
--   The Leaf Sq Pf construction uses the sq comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSqPf.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSqPf.lean#L16-L20

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSqPf

theorem LateralTheory.E.LeafSqPf.sq_comm (R : Type) [CommRing R] {U E' E : Spc} (f : U ⟶ E) (g : E' ⟶ E) (n : ℤ) :
    ((chains R).map (pullback.snd f g)).f n ≫ ((chains R).map g).f n =
      ((chains R).map (pullback.fst f g)).f n ≫ ((chains R).map f).f n := by sorry
