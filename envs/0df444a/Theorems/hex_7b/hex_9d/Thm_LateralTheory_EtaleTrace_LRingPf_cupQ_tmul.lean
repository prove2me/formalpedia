-- Prove2me | Theorems.hex_7b.hex_9d.Thm_LateralTheory_EtaleTrace_LRingPf_cupQ_tmul
-- name    : LateralTheory.EtaleTrace.LRingPf.cupQ_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:27:03.902289+00:00
-- url     : https://prove2.me/theorems/7b9d9058-fd7f-5349-a714-b4921ecb1169
-- title:
--   LRing Pf: cup Q tmul
-- statement:
--   The LRing Pf construction uses the cup Q tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L183-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L183-L185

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
variable (l : ℕ) [Fact l.Prime]

theorem LateralTheory.EtaleTrace.LRingPf.cupQ_tmul (h11 : A11) (X : Scheme.{0}) {n m r : ℤ} (h : n + m = r) (x : Hl l (sch.obj X) n 0) (y : Hl l (sch.obj X) m 0) :
    cupQ l h11 X h ((1 : ℚ_[l]) ⊗ₜ x) ((1 : ℚ_[l]) ⊗ₜ y) = (1 : ℚ_[l]) ⊗ₜ cupL l (sch.obj X) h h11 x y := by sorry
