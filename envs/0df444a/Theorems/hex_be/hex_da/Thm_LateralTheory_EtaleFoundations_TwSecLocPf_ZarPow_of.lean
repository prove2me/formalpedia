-- Prove2me | Theorems.hex_be.hex_da.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_ZarPow_of
-- name    : LateralTheory.EtaleFoundations.TwSecLocPf.ZarPow_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:42:03.541682+00:00
-- url     : https://prove2.me/theorems/beda43d3-9c46-5815-9f15-36df1ed56e6f
-- title:
--   Tw Sec Loc Pf: Zar Pow of
-- statement:
--   The Tw Sec Loc Pf construction uses the Zar Pow of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwSecLocPfZarR.lean#L11-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwSecLocPfZarR.lean#L11-L43

import Definitions.hex_11.hex_2f.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfR
import Definitions.hex_7d.hex_30.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfZarR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwSecLocPf

theorem LateralTheory.EtaleFoundations.TwSecLocPf.ZarPow_of (hA : AlgPow) : ZarPow := by sorry
