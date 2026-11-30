-- Prove2me | Theorems.hex_d3.hex_25.Thm_LateralTheory_EtaleTrace_LRingPf_pull_cast
-- name    : LateralTheory.EtaleTrace.LRingPf.pull_cast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:28:03.795516+00:00
-- url     : https://prove2.me/theorems/d325cbaf-c884-497b-8c19-e12051beb297
-- title:
--   LRing Pf: pull cast
-- statement:
--   The LRing Pf construction uses the pull cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L32-L34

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
variable {q : ℕ} {E : Spc}

theorem LateralTheory.EtaleTrace.LRingPf.pull_cast {E' : Spc} (f : E ⟶ E') {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') (x : Ht q E' n i) :
    pull _ f _ _ (Ht.cast h1 h2 x) = Ht.cast h1 h2 (pull _ f _ _ x : Ht q E n i) := by sorry
