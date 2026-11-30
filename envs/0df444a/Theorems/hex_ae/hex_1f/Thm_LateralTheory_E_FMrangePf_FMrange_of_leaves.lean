-- Prove2me | Theorems.hex_ae.hex_1f.Thm_LateralTheory_E_FMrangePf_FMrange_of_leaves
-- name    : LateralTheory.E.FMrangePf.FMrange_of_leaves
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:27.101467+00:00
-- url     : https://prove2.me/theorems/ae1f3b14-54a1-4a8e-b606-45d2057e2cb7
-- title:
--   FMrange Pf: FMrange of leaves
-- statement:
--   The FMrange Pf construction uses the FMrange of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePf.lean#L116-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePf.lean#L116-L117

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

theorem LateralTheory.E.FMrangePf.FMrange_of_leaves (hI : IdemLift) (hQ : QcIdem) : FMrange := by sorry
