-- Prove2me | Theorems.hex_d2.hex_c2.Thm_LateralTheory_E_MulPf_ulift_smul_eq
-- name    : LateralTheory.E.MulPf.ulift_smul_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:29:10.822927+00:00
-- url     : https://prove2.me/theorems/d2c2578d-e8a6-5dcd-b7ea-efda7507dd4e
-- title:
--   Mul Pf: ulift smul eq
-- statement:
--   The Mul Pf construction uses the ulift smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UliftSmulEq.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UliftSmulEq.lean#L59-L65

import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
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
open LateralTheory LateralTheory.E LateralTheory.E.MulPf

theorem LateralTheory.E.MulPf.ulift_smul_eq {q : ℕ} {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M] (c : ULift.{1} (ZMod q)) (v : M) :
    c • v = ((c.down.cast : ℤ)) • v := by sorry
