-- Prove2me | Theorems.hex_49.hex_92.Thm_UpperTheory_Cb_BimoduleProjections_sq_bij
-- name    : UpperTheory.Cb.BimoduleProjections.sq_bij
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:51:57.269224+00:00
-- url     : https://prove2.me/theorems/4992e00d-618b-463b-8c31-78dbf9f7136a
-- title:
--   Bimodule Projections: sq bij
-- statement:
--   The Bimodule Projections construction uses the sq bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L42-L52

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections

theorem UpperTheory.Cb.BimoduleProjections.sq_bij (q : ℕ) (i m : ℤ) {P P' Q Q' : Scheme.{0}} (f1 : P' ⟶ P) (f2 : Q' ⟶ Q) (u : P ⟶ Q) (v : P' ⟶ Q')
    (h : f1 ≫ u = v ≫ f2) (b1 : Function.Bijective (pl q i f1 m)) (b2 : Function.Bijective (pl q i f2 m)) :
    Function.Bijective (pl q i u m) ↔ Function.Bijective (pl q i v m) := by sorry
