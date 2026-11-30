-- Prove2me | Theorems.hex_74.hex_ef.Thm_LateralTheory_E_LeafFreeLocPf_etLoc_top
-- name    : LateralTheory.E.LeafFreeLocPf.etLoc_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:46.317734+00:00
-- url     : https://prove2.me/theorems/74ef75b6-1bee-5d24-bbd7-f96ab6a7db5e
-- title:
--   Leaf Free Loc Pf: et Loc top
-- statement:
--   The Leaf Free Loc Pf construction uses the et Loc top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFreeLocPf.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFreeLocPf.lean#L8-L9

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_cb.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_LeafFreeLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafFreeLocPf

theorem LateralTheory.E.LeafFreeLocPf.etLoc_top {T : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ T) → Prop} (h : ∀ V k, P V k) : EtLoc T P := by sorry
