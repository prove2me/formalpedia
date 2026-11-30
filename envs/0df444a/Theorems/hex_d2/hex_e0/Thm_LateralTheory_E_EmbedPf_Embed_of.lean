-- Prove2me | Theorems.hex_d2.hex_e0.Thm_LateralTheory_E_EmbedPf_Embed_of
-- name    : LateralTheory.E.EmbedPf.Embed_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:03:21.348785+00:00
-- url     : https://prove2.me/theorems/d2e004f3-41a0-5aa1-b158-ec61aa9a7bfd
-- title:
--   Embed Pf: Embed of
-- statement:
--   The Embed Pf construction uses the Embed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleEmbedding.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleEmbedding.lean#L49-L56

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_97.hex_05.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
open LateralTheory LateralTheory.E LateralTheory.E.EmbedPf

theorem LateralTheory.E.EmbedPf.Embed_of (hA : AffClosed) (hC : Chart) : LateralTheory.E.ChowGraphCut.Embed := by sorry
