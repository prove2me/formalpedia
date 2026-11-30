-- Prove2me | Theorems.hex_7f.hex_b5.Thm_LateralTheory_E_E4_leafPtIso
-- name    : LateralTheory.E.E4.leafPtIso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:25:42.20255+00:00
-- url     : https://prove2.me/theorems/7fb51ad8-3af3-5a9a-8075-2d7d5ecef4fe
-- title:
--   E4: leaf Pt Iso
-- statement:
--   The E4 construction uses the leaf Pt Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtPf.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtPf.lean#L26-L44

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_f1.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafPtPf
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
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.leafPtIso (k : Type) [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Sp k) [IsProper p]
    (hd : topologicalKrullDim X ≤ 0) : IsIso p := by sorry
