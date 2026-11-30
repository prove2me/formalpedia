-- Prove2me | Theorems.hex_a0.hex_56.Thm_LateralTheory_E_AICOpenPf_AICOpen_of
-- name    : LateralTheory.E.AICOpenPf.AICOpen_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:58.791208+00:00
-- url     : https://prove2.me/theorems/a0561fb3-14f9-5006-9214-3f424b99a4b7
-- title:
--   AICOpen Pf: AICOpen of
-- statement:
--   The AICOpen Pf construction uses the AICOpen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AICOpenPf.lean#L39-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AICOpenPf.lean#L39-L91

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_bd.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_AICOpenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICOpenPf
open LateralTheory.E.t_E2Cut LateralTheory.E.SteinPf

theorem LateralTheory.E.AICOpenPf.AICOpen_of : AICOpen := by sorry
