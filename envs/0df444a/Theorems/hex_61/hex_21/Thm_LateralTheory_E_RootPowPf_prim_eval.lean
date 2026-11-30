-- Prove2me | Theorems.hex_61.hex_21.Thm_LateralTheory_E_RootPowPf_prim_eval
-- name    : LateralTheory.E.RootPowPf.prim_eval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:27:39.68295+00:00
-- url     : https://prove2.me/theorems/61216d19-6963-5ef8-a240-f94ac13e7cde
-- title:
--   Root Pow Pf: prim eval
-- statement:
--   The Root Pow Pf construction uses the prim eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootPowPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootPowPf.lean#L8-L12

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_eb.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_RootPowPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.RootPowPf

theorem LateralTheory.E.RootPowPf.prim_eval {q : ℕ} {A : Type} [CommRing A] (ζ : Prim q A) : IsRoot (cyclotomic q A) ζ.1 := by sorry
