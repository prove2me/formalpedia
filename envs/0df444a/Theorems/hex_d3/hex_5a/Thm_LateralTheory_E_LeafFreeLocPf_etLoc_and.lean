-- Prove2me | Theorems.hex_d3.hex_5a.Thm_LateralTheory_E_LeafFreeLocPf_etLoc_and
-- name    : LateralTheory.E.LeafFreeLocPf.etLoc_and
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:51:45.727558+00:00
-- url     : https://prove2.me/theorems/d35ad92e-bfbd-4aab-a16c-e2d55d7d0a63
-- title:
--   Leaf Free Loc Pf: et Loc and
-- statement:
--   The Leaf Free Loc Pf construction uses the et Loc and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFreeLocPf.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFreeLocPf.lean#L11-L15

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

theorem LateralTheory.E.LeafFreeLocPf.etLoc_and {T : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ T) → Prop} (hP : EtLoc T P) (hQ : EtLoc T Q) :
    EtLoc T (fun V k => P V k ∧ Q V k) := by sorry
