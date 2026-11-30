-- Prove2me | Theorems.hex_d3.hex_1c.Thm_LateralTheory_E_LeafPreTensLocInjPf_tens_res_of
-- name    : LateralTheory.E.LeafPreTensLocInjPf.tens_res_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:59:50.187138+00:00
-- url     : https://prove2.me/theorems/d31c5ed0-5e05-4c63-8c63-5cdfd496945e
-- title:
--   Leaf Pre Tens Loc Inj Pf: tens res of
-- statement:
--   The Leaf Pre Tens Loc Inj Pf construction uses the tens res of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPreTensLocInjPf.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPreTensLocInjPf.lean#L42-L50

import Definitions.hex_20.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensMonoPf
import Definitions.hex_b1.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LeafPreTensLocInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafPreTensLocInjPf
open LateralTheory.E.LeafTensMonoPf LateralTheory.E.LeafTwPairExistsPf LateralTheory.E.LeafPairExtPf2
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafPreTensLocInjPf.tens_res_of {I J : Cx R} {V U : Scheme.{0}} (g : V ⟶ U) (w : ℤ) (p : {p : ℤ × ℤ // p.1 + p.2 = w})
    (t : Sec (I.X p.1.1) U ⊗[ULift.{1} R] Sec (J.X p.1.2) U) :
    Tens.res g w (DirectSum.of _ p t) =
      DirectSum.of _ p (TensorProduct.map ((I.X p.1.1).obj.map g.op).hom ((J.X p.1.2).obj.map g.op).hom t) := by sorry
