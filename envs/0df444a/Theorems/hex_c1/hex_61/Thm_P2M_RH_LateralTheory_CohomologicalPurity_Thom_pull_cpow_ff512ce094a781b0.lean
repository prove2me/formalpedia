-- Prove2me | Theorems.hex_c1.hex_61.Thm_P2M_RH_LateralTheory_CohomologicalPurity_Thom_pull_cpow_ff512ce094a781b0
-- name    : P2M_RH_LateralTheory_CohomologicalPurity_Thom_pull_cpow_ff512ce094a781b0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:27.733446+00:00
-- url     : https://prove2.me/theorems/c1613cc1-7bec-51f0-a071-318590df6766
-- title:
--   P2 M RH Lateral Theory Cohomological Purity Thom pull cpow ff512ce094a781b0: P2 M RH Lateral Theory Cohomological Purity Thom pull cpow ff512ce094a781b0
-- statement:
--   The P2 M RH Lateral Theory Cohomological Purity Thom pull cpow ff512ce094a781b0 construction uses the P2 M RH Lateral Theory Cohomological Purity Thom pull cpow ff512ce094a781b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauResPf.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauResPf.lean#L13-L18

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_5e.hex_fd.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauResPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem P2M_RH_LateralTheory_CohomologicalPurity_Thom_pull_cpow_ff512ce094a781b0 (h : DivisorNaturality) (q : ℕ) [NeZero q] {E E' : Spc} (f : E ⟶ E') (hI : Inv q E') (x : Ht q E' 2 1) :
    ∀ k : ℕ, pull _ f (tw q k) (2 * k) (cpow q x k) = cpow q (pull _ f (tw q 1) 2 x) k
  := by sorry

alias «LateralTheory».«CohomologicalPurity».«Thom».«pull_cpow» := P2M_RH_LateralTheory_CohomologicalPurity_Thom_pull_cpow_ff512ce094a781b0
