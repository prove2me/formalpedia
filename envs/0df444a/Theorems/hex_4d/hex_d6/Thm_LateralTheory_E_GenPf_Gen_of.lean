-- Prove2me | Theorems.hex_4d.hex_d6.Thm_LateralTheory_E_GenPf_Gen_of
-- name    : LateralTheory.E.GenPf.Gen_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:29:25.99174+00:00
-- url     : https://prove2.me/theorems/4dd62383-0d02-53fa-9b9b-ab198166b4f4
-- title:
--   Gen Pf: Gen of
-- statement:
--   The Gen Pf construction uses the Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L233-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L233-L245

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf

theorem LateralTheory.E.GenPf.Gen_of (hR : RootPow) : LateralTheory.E.MulPf.Gen := by sorry
