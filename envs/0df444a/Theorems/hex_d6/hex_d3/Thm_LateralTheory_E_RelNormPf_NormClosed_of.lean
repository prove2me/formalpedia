-- Prove2me | Theorems.hex_d6.hex_d3.Thm_LateralTheory_E_RelNormPf_NormClosed_of
-- name    : LateralTheory.E.RelNormPf.NormClosed_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:23.472164+00:00
-- url     : https://prove2.me/theorems/d6d3ac3d-9e6c-5f32-87c4-ddf49a9f6d05
-- title:
--   Rel Norm Pf: Norm Closed of
-- statement:
--   The Rel Norm Pf construction uses the Norm Closed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean#L58-L66

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_fe.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf

theorem LateralTheory.E.RelNormPf.NormClosed_of (hL : NormLocal) : NormClosed := by sorry
