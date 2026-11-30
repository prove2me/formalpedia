-- Prove2me | Theorems.hex_cd.hex_08.Thm_LateralTheory_E_LeafTw0LocGenPf_loc_top
-- name    : LateralTheory.E.LeafTw0LocGenPf.loc_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:02:20.099738+00:00
-- url     : https://prove2.me/theorems/cd08b9a5-0165-5a43-9b74-943a425c5b7d
-- title:
--   Leaf Tw0 Loc Gen Pf: loc top
-- statement:
--   The Leaf Tw0 Loc Gen Pf construction uses the loc top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocGenOf.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocGenOf.lean#L9-L10

import Definitions.hex_e4.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_Geo
import Definitions.hex_49.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocGenOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocGenPf
open LateralTheory.E.LeafTw0LocGenPfA LateralTheory.E.LeafTw0LocGenPfB

theorem LateralTheory.E.LeafTw0LocGenPf.loc_top {U : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : ∀ V g, P V g) : Loc U P := by sorry
