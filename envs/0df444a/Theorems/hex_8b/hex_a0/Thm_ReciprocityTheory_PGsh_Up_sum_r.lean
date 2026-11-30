-- Prove2me | Theorems.hex_8b.hex_a0.Thm_ReciprocityTheory_PGsh_Up_sum_r
-- name    : ReciprocityTheory.PGsh.Up.sum_r
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:08:46.567873+00:00
-- url     : https://prove2.me/theorems/8ba072a7-4af3-464e-afef-3fb25dabd8e4
-- title:
--   Up: sum r
-- statement:
--   The Up construction uses the sum r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/UnramifiedCokernelLengthOfLengthEigenLengthProduct.lean#L129-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/UnramifiedCokernelLengthOfLengthEigenLengthProduct.lean#L129-L171

import Definitions.hex_c0.hex_27.Def_ReciprocityTheory_DualLattices_EigenLengthFrobeniusStatement
import Definitions.hex_5d.hex_fa.Def_ReciprocityTheory_DualLattices_FrobEqOfLe
import Definitions.hex_03.hex_e5.Def_ReciprocityTheory_DualLattices_StdJForm
import Definitions.hex_a8.hex_81.Def_ReciprocityTheory_DualLattices_UnramifiedCokernelLowerBoundOf
import Definitions.hex_71.hex_d0.Def_ReciprocityTheory_DualLattices_UnramifiedCokernelLengthOfLengthEigenLengthProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R}

theorem ReciprocityTheory.PGsh.Up.sum_r (hS : HodgeTateSetting p v R O σ cp) (H : HodgeTateDatum p g v R O σ cp)
    (U : UnramData p g v R O σ cp H) : ∑ i, U.r i = g := by sorry
