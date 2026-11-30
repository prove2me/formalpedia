-- Prove2me | Theorems.hex_7d.hex_b2.Thm_LateralTheory_E_LeafQCQSInductPf_exists_list
-- name    : LateralTheory.E.LeafQCQSInductPf.exists_list
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:05:06.740144+00:00
-- url     : https://prove2.me/theorems/7db283eb-76b2-55e6-98c8-5e9a7407db3b
-- title:
--   Leaf QCQSInduct Pf: exists list
-- statement:
--   The Leaf QCQSInduct Pf construction uses the exists list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQCQSInductPf.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQCQSInductPf.lean#L35-L50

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

theorem LateralTheory.E.LeafQCQSInductPf.exists_list {X : Scheme.{0}} (W : X.Opens) (hW : IsCompact (W : Set X)) :
    ∃ L : List X.Opens, (∀ u ∈ L, IsAffineOpen u) ∧ (∀ u ∈ L, u ≤ W) ∧ ∀ x ∈ W, ∃ u ∈ L, x ∈ u := by sorry
