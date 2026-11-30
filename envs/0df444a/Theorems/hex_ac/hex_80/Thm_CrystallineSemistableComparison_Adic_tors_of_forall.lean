-- Prove2me | Theorems.hex_ac.hex_80.Thm_CrystallineSemistableComparison_Adic_tors_of_forall
-- name    : CrystallineSemistableComparison.Adic.tors_of_forall
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:30:41.247944+00:00
-- url     : https://prove2.me/theorems/ac802f0d-41c0-4466-9586-aad901f89876
-- title:
--   Adic: tors of forall
-- statement:
--   The Adic construction uses the tors of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TorsOfForall.lean#L30-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TorsOfForall.lean#L30-L52

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime]
variable {M : Type*} [AddCommGroup M] [Module ℤ_[l] M]

theorem CrystallineSemistableComparison.Adic.tors_of_forall [Module.Finite ℤ_[l] M] (x : M)
    (h : ∀ k : ℕ, ∃ w t : M, (∃ n : ℕ, (l : ℤ_[l]) ^ n • t = 0) ∧ x = (l : ℤ_[l]) ^ k • w + t) :
    ∃ n : ℕ, (l : ℤ_[l]) ^ n • x = 0 := by sorry
