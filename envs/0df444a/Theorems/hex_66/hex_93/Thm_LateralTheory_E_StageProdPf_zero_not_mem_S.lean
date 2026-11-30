-- Prove2me | Theorems.hex_66.hex_93.Thm_LateralTheory_E_StageProdPf_zero_not_mem_S
-- name    : LateralTheory.E.StageProdPf.zero_not_mem_S
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:00:07.681608+00:00
-- url     : https://prove2.me/theorems/669396f3-d3cf-5e55-8b1e-3fd4e791882d
-- title:
--   Stage Prod Pf: zero not mem S
-- statement:
--   The Stage Prod Pf construction uses the zero not mem S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StageProdPf.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StageProdPf.lean#L9-L13

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_3d.hex_48.Def_Development_EtaleCohomology_EtaleSheaves_StageProdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.StageProdPf
open LateralTheory.E.PartDiagCut

theorem LateralTheory.E.StageProdPf.zero_not_mem_S {B : Type} [CommRing B] (I : Ideal B) (P : LateralTheory.E.PartDiagCut.Part (B ⧸ I)) (e : P.1) :
    (0 : B) ∉ S I e.1 := by sorry
