-- Prove2me | Theorems.hex_cf.hex_29.Thm_LateralTheory_E_LeafPreTensLocInjPf_tens_res_comp
-- name    : LateralTheory.E.LeafPreTensLocInjPf.tens_res_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:58:47.268449+00:00
-- url     : https://prove2.me/theorems/cf29ba89-16f7-580c-a549-d09b948b9624
-- title:
--   Leaf Pre Tens Loc Inj Pf: tens res comp
-- statement:
--   The Leaf Pre Tens Loc Inj Pf construction uses the tens res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPreTensLocInjPf.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPreTensLocInjPf.lean#L64-L71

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

theorem LateralTheory.E.LeafPreTensLocInjPf.tens_res_comp {I J : Cx R} {W V U : Scheme.{0}} (k : W ⟶ V) (g : V ⟶ U) (w : ℤ) (z : Tens I J U w) :
    Tens.res (k ≫ g) w z = Tens.res k w (Tens.res g w z) := by sorry
