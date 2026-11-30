-- Prove2me | Theorems.hex_cc.hex_8f.Thm_LateralTheory_E_LeafTwTensExistsPf_lift_eq
-- name    : LateralTheory.E.LeafTwTensExistsPf.lift_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:09:06.833763+00:00
-- url     : https://prove2.me/theorems/cc8f2ef2-59a5-59cd-ab5d-56538e20745a
-- title:
--   Leaf Tw Tens Exists Pf: lift eq
-- statement:
--   The Leaf Tw Tens Exists Pf construction uses the lift eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExistsPf.lean#L83-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExistsPf.lean#L83-L96

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_0c.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExistsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC MonoidalCategory
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensExistsPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafTwTensExistsPf.lift_eq (I J : Cx R) (U : Scheme.{0}) (w : ℤ) (x : Tens I J U w) :
    (tau I J).lift U w x = ((toSheafify Scheme.etaleTopology ((P I J).X w)).app (op U)).hom (Phi I J U w x) := by sorry
