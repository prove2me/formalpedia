-- Prove2me | Theorems.hex_49.hex_d0.Thm_LateralTheory_E_LeafQCQSInductPf_mem_V
-- name    : LateralTheory.E.LeafQCQSInductPf.mem_V
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:04.353718+00:00
-- url     : https://prove2.me/theorems/49d0d786-7fb5-50e0-a84c-f424a999677a
-- title:
--   Leaf QCQSInduct Pf: mem V
-- statement:
--   The Leaf QCQSInduct Pf construction uses the mem V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQCQSInductPf.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQCQSInductPf.lean#L61-L63

import Definitions.hex_3f.hex_b2.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjFPPf
import Definitions.hex_f1.hex_62.Def_Development_EtaleCohomology_EtaleSheaves_LeafQCQSInductPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafQCQSInductPf

theorem LateralTheory.E.LeafQCQSInductPf.mem_V {X : Scheme.{0}} (L : List X.Opens) (x : X) :
    x ∈ (⨆ u ∈ L, u : X.Opens) ↔ ∃ u ∈ L, x ∈ u := by sorry
