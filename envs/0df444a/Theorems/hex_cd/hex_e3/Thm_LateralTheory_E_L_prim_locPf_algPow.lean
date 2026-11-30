-- Prove2me | Theorems.hex_cd.hex_e3.Thm_LateralTheory_E_L_prim_locPf_algPow
-- name    : LateralTheory.E.L_prim_locPf.algPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:01:09.805199+00:00
-- url     : https://prove2.me/theorems/cde34869-316f-591d-91da-bd2cc2a21d05
-- title:
--   L prim loc Pf: alg Pow
-- statement:
--   The L prim loc Pf construction uses the alg Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L122-L135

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

theorem LateralTheory.E.L_prim_locPf.algPow : AlgPow := by sorry
