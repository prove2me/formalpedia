-- Prove2me | Theorems.hex_b8.hex_f7.Thm_LateralTheory_E_FMrangePf_FMrange_of
-- name    : LateralTheory.E.FMrangePf.FMrange_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:26:32.115963+00:00
-- url     : https://prove2.me/theorems/b8f73f0a-1283-5013-bcba-aa10d38691f9
-- title:
--   FMrange Pf: FMrange of
-- statement:
--   The FMrange Pf construction uses the FMrange of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePf.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePf.lean#L98-L114

import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf Topology
open LateralTheory LateralTheory.E LateralTheory.E.FMrangePf

theorem LateralTheory.E.FMrangePf.FMrange_of (hC : RRsub) : FMrange := by sorry
