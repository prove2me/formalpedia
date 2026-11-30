-- Prove2me | Theorems.hex_5e.hex_0a.Thm_LateralTheory_E_LeafPreTensLocInjPf_lift_of
-- name    : LateralTheory.E.LeafPreTensLocInjPf.lift_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:58:43.493846+00:00
-- url     : https://prove2.me/theorems/5e0a2ab6-7cc1-5f0b-91af-4962f1a06e53
-- title:
--   Leaf Pre Tens Loc Inj Pf: lift of
-- statement:
--   The Leaf Pre Tens Loc Inj Pf construction uses the lift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPreTensLocInjPf.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPreTensLocInjPf.lean#L52-L58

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

theorem LateralTheory.E.LeafPreTensLocInjPf.lift_of {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0}) (w : ℤ) (p : {p : ℤ × ℤ // p.1 + p.2 = w})
    (t : Sec (I.X p.1.1) U ⊗[ULift.{1} R] Sec (J.X p.1.2) U) :
    μ.lift U w (DirectSum.of _ p t) = TensorProduct.lift (μ.mul U p.1.1 p.1.2 w p.2) t := by sorry
