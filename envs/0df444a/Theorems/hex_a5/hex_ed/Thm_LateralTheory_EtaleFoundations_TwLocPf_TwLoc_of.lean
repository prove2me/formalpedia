-- Prove2me | Theorems.hex_a5.hex_ed.Thm_LateralTheory_EtaleFoundations_TwLocPf_TwLoc_of
-- name    : LateralTheory.EtaleFoundations.TwLocPf.TwLoc_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:39:35.922185+00:00
-- url     : https://prove2.me/theorems/a5ed9d29-d818-5767-ac25-2412c58b3e6e
-- title:
--   Tw Loc Pf: Tw Loc of
-- statement:
--   The Tw Loc Pf construction uses the Tw Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwLocPfR.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwLocPfR.lean#L30-L32

import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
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
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwLocPf

theorem LateralTheory.EtaleFoundations.TwLocPf.TwLoc_of (h1 : TwSecLoc) (h2 : TwTors) : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc := by sorry
