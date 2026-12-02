-- Prove2me | Theorems.hex_84.hex_e0.Thm_LateralTheory_E_SHLocPf_etaleClosed_point_lifts_simple_roots_monic
-- name    : LateralTheory.E.SHLocPf.etaleClosed_point_lifts_simple_roots_monic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:24.225545+00:00
-- url     : https://prove2.me/theorems/84e01a7c-b4c2-5350-bb33-6d11312fdb34
-- title:
--   SHLoc Pf: etale Closed point lifts simple roots monic
-- statement:
--   The SHLoc Pf construction uses the etale Closed point lifts simple roots monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHLocPf.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHLocPf.lean#L34-L54

import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_24.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_SHLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.SHLocPf

theorem LateralTheory.E.SHLocPf.etaleClosed_point_lifts_simple_roots_monic : Lift := by sorry
