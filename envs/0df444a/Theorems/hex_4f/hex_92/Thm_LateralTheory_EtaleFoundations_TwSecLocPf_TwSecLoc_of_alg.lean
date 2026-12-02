-- Prove2me | Theorems.hex_4f.hex_92.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_TwSecLoc_of_alg
-- name    : LateralTheory.EtaleFoundations.TwSecLocPf.TwSecLoc_of_alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:42:03.796882+00:00
-- url     : https://prove2.me/theorems/4f9275b7-ad9a-535d-bb6e-97d497da9372
-- title:
--   Tw Sec Loc Pf: Tw Sec Loc of alg
-- statement:
--   The Tw Sec Loc Pf construction uses the Tw Sec Loc of alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwSecLocPfZarR.lean#L45-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwSecLocPfZarR.lean#L45-L45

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

theorem LateralTheory.EtaleFoundations.TwSecLocPf.TwSecLoc_of_alg (hA : AlgPow) : LateralTheory.EtaleFoundations.TwLocPf.TwSecLoc := by sorry
