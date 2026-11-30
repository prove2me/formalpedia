-- Prove2me | Theorems.hex_71.hex_05.Thm_P2M_LateralTheory_E_LeafTruncPf_mono_H___3f187dbc63b0
-- name    : P2M_LateralTheory_E_LeafTruncPf_mono_H___3f187dbc63b0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:40:14.539134+00:00
-- url     : https://prove2.me/theorems/71057760-d39c-5a15-9d90-bdbda4bad206
-- title:
--   P2 M Lateral Theory E Leaf Trunc Pf mono H   3f187dbc63b0: P2 M Lateral Theory E Leaf Trunc Pf mono H   3f187dbc63b0
-- statement:
--   The P2 M Lateral Theory E Leaf Trunc Pf mono H   3f187dbc63b0 construction uses the P2 M Lateral Theory E Leaf Trunc Pf mono H   3f187dbc63b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTruncPf.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTruncPf.lean#L11-L17

import Definitions.hex_3e.hex_3b.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostRelCut
import Definitions.hex_ff.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_LeafTruncPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Pretriangulated Triangulated
open LateralTheory LateralTheory.E LateralTheory.E.LeafTruncPf
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

theorem P2M_LateralTheory_E_LeafTruncPf_mono_H___3f187dbc63b0 (Y : DerivedCategory C) (n : ℤ) :
    Mono ((DerivedCategory.homologyFunctor C n).map
      ((DerivedCategory.TStructure.t.truncLTι (n + 1)).app Y)) := by sorry

alias «LateralTheory».«E».«LeafTruncPf».«mono_H_ι» := P2M_LateralTheory_E_LeafTruncPf_mono_H___3f187dbc63b0
