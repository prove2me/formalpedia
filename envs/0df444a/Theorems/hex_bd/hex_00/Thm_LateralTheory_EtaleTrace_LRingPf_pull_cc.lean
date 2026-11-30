-- Prove2me | Theorems.hex_bd.hex_00.Thm_LateralTheory_EtaleTrace_LRingPf_pull_cc
-- name    : LateralTheory.EtaleTrace.LRingPf.pull_cc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:02.224115+00:00
-- url     : https://prove2.me/theorems/bd00a7d5-749f-569f-9dd0-2dbf1b3477a8
-- title:
--   LRing Pf: pull cc
-- statement:
--   The LRing Pf construction uses the pull cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L157-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L157-L159

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable {q : ℕ} {E E' : Spc} {n m r : ℤ} (h : n + m = r)

theorem LateralTheory.EtaleTrace.LRingPf.pull_cc (h6 : DivisorNaturality) [NeZero q] (f : E ⟶ E') (a : Ht q E' n 0) (b : Ht q E' m 0) :
    pull _ f _ _ (Ht.cast h (add_zero 0) (cup q a b)) = Ht.cast h (add_zero 0) (cup q (pull _ f _ _ a) (pull _ f _ _ b)) := by sorry
