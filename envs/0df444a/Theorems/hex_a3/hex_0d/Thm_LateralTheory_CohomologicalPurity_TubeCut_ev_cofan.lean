-- Prove2me | Theorems.hex_a3.hex_0d.Thm_LateralTheory_CohomologicalPurity_TubeCut_ev_cofan
-- name    : LateralTheory.CohomologicalPurity.TubeCut.ev_cofan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:53.996157+00:00
-- url     : https://prove2.me/theorems/a30d49b9-6750-5025-956d-8818e9f6637c
-- title:
--   Tube Cut: ev cofan
-- statement:
--   The Tube Cut construction uses the ev cofan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafUnivSumPf.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafUnivSumPf.lean#L12-L15

import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
import Definitions.hex_bd.hex_e4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafUnivSumPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.ev_cofan {A : Type} {X : A → PSh} (c : Cofan X) (hc : IsColimit c) (U : AlgebraicGeometry.Scheme.{0}ᵒᵖ) :
    Nonempty (IsColimit (Cofan.mk (c.pt.obj U) fun a => (c.inj a).app U)) := by sorry
