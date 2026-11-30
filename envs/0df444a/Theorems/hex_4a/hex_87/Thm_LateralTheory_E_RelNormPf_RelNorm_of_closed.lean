-- Prove2me | Theorems.hex_4a.hex_87.Thm_LateralTheory_E_RelNormPf_RelNorm_of_closed
-- name    : LateralTheory.E.RelNormPf.RelNorm_of_closed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:01.756507+00:00
-- url     : https://prove2.me/theorems/4a876d21-5b5e-5dd2-a843-65973dade9c3
-- title:
--   Rel Norm Pf: Rel Norm of closed
-- statement:
--   The Rel Norm Pf construction uses the Rel Norm of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean#L68-L77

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

theorem LateralTheory.E.RelNormPf.RelNorm_of_closed (hN : NormClosed) : LateralTheory.E.SteinPf.RelNorm := by sorry
