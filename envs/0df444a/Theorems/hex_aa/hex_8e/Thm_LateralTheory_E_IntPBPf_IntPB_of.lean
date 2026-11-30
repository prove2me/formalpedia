-- Prove2me | Theorems.hex_aa.hex_8e.Thm_LateralTheory_E_IntPBPf_IntPB_of
-- name    : LateralTheory.E.IntPBPf.IntPB_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:49:22.956381+00:00
-- url     : https://prove2.me/theorems/aa8ec87c-e8f8-40d7-8a8c-6a74012b90ed
-- title:
--   Int PBPf: Int PB of
-- statement:
--   The Int PBPf construction uses the Int PB of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntPBPf.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntPBPf.lean#L16-L22

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntPBPf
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
open LateralTheory LateralTheory.E LateralTheory.E.IntPBPf

theorem LateralTheory.E.IntPBPf.IntPB_of (hH : IntHens) (hF : IntFib) : LateralTheory.E.t_E2Cut.IntPB := by sorry
