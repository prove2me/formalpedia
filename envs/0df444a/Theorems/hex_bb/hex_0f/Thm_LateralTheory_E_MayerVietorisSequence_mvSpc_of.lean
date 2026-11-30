-- Prove2me | Theorems.hex_bb.hex_0f.Thm_LateralTheory_E_MayerVietorisSequence_mvSpc_of
-- name    : LateralTheory.E.MayerVietorisSequence.mvSpc_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:48:24.308901+00:00
-- url     : https://prove2.me/theorems/bb0f129c-0bf8-5d0a-9fde-6451b0714f0f
-- title:
--   Mayer Vietoris Sequence: mv Spc of
-- statement:
--   The Mayer Vietoris Sequence construction uses the mv Spc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean#L128-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean#L128-L140

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MayerVietorisSequence

theorem LateralTheory.E.MayerVietorisSequence.mvSpc_of (hE : SES) (hL : LES) : MVSpc := by sorry
