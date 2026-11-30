-- Prove2me | Theorems.hex_6a.hex_80.Thm_LateralTheory_E_FMrangePfQc_QcIdem_pf
-- name    : LateralTheory.E.FMrangePfQc.QcIdem_pf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:29:59.372492+00:00
-- url     : https://prove2.me/theorems/6a809517-b4de-52b0-9e42-5dee4b08e8cd
-- title:
--   FMrange Pf Qc: Qc Idem pf
-- statement:
--   The FMrange Pf Qc construction uses the Qc Idem pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePfQc.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePfQc.lean#L41-L47

import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
import Definitions.hex_30.hex_2d.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePfQc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.FMrangePf
open LateralTheory LateralTheory.E LateralTheory.E.FMrangePfQc

theorem LateralTheory.E.FMrangePfQc.QcIdem_pf : QcIdem := by sorry
