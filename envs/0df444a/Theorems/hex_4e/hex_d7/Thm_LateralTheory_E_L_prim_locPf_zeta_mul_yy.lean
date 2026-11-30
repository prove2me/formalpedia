-- Prove2me | Theorems.hex_4e.hex_d7.Thm_LateralTheory_E_L_prim_locPf_zeta_mul_yy
-- name    : LateralTheory.E.L_prim_locPf.zeta_mul_yy
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:12.234999+00:00
-- url     : https://prove2.me/theorems/4ed7395a-2871-5754-8e69-b8dccfaeb0c3
-- title:
--   L prim loc Pf: zeta mul yy
-- statement:
--   The L prim loc Pf construction uses the zeta mul yy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L52-L59

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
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
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) (x : A)

theorem LateralTheory.E.L_prim_locPf.zeta_mul_yy (a : ℕ) : ζ.1 ^ a * yy ζ x a = x := by sorry
