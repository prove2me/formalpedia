-- Prove2me | Theorems.hex_9d.hex_88.Thm_LateralTheory_EtaleTrace_LRingPf_cast_usmul
-- name    : LateralTheory.EtaleTrace.LRingPf.cast_usmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:27:03.718956+00:00
-- url     : https://prove2.me/theorems/9d885018-6961-5080-b75a-5dfa1523bac9
-- title:
--   LRing Pf: cast usmul
-- statement:
--   The LRing Pf construction uses the cast usmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L24-L26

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

theorem LateralTheory.EtaleTrace.LRingPf.cast_usmul {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') (k : ℤˣ) (x : Ht q E n i) :
    Ht.cast h1 h2 (k • x) = k • Ht.cast h1 h2 x := by sorry
