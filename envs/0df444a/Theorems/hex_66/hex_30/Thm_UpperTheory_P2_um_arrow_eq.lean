-- Prove2me | Theorems.hex_66.hex_30.Thm_UpperTheory_P2_um_arrow_eq
-- name    : UpperTheory.P2.um_arrow_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:55.965439+00:00
-- url     : https://prove2.me/theorems/6630ccf4-230f-5a7d-85b8-aebbf387e96a
-- title:
--   P2: um arrow eq
-- statement:
--   The P2 construction uses the um arrow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L237-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L237-L247

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {N p : ℕ} {T : Scheme.{0}}

theorem UpperTheory.P2.um_arrow_eq {A : Type} [CommRing A] {X Y X' Y' : Um N A} (hx : X = X') (hy : Y = Y') (a : X ⟶ Y) (a' : X' ⟶ Y')
    (h : a.1.1 = 1) (h' : a'.1.1 = 1) : a = eqToHom hx ≫ a' ≫ eqToHom hy.symm := by sorry
