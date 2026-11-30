-- Prove2me | Theorems.hex_5d.hex_f4.Thm_LateralTheory_EtaleTrace_bilin_ext_one_tmul
-- name    : LateralTheory.EtaleTrace.bilin_ext_one_tmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:14.665867+00:00
-- url     : https://prove2.me/theorems/5df4bf80-72d1-547f-9cdc-b41edb36cd79
-- title:
--   Etale Trace: bilin ext one tmul
-- statement:
--   The Etale Trace construction uses the bilin ext one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LKunnethCut.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LKunnethCut.lean#L10-L27

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_fc.hex_c6.Def_Development_EtaleCohomology_EtaleTrace_LKunnethCut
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
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.bilin_ext_one_tmul (l : ℕ) [Fact l.Prime] {M N W : Type 1} [AddCommGroup M] [Module ℤ_[l] M] [AddCommGroup N]
    [Module ℤ_[l] N] [AddCommGroup W] [Module ℚ_[l] W]
    (f g : (ℚ_[l] ⊗[ℤ_[l]] M) ⊗[ℚ_[l]] (ℚ_[l] ⊗[ℤ_[l]] N) →ₗ[ℚ_[l]] W)
    (h : ∀ x y, f ((1 ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y)) = g ((1 ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y))) : f = g := by sorry
