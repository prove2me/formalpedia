-- Prove2me | Theorems.hex_6c.hex_8a.Thm_CrystallineSemistableComparison_Adic_IsSys_pow_nsmul_eq_zero
-- name    : CrystallineSemistableComparison.Adic.IsSys.pow_nsmul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:13:42.513383+00:00
-- url     : https://prove2.me/theorems/6c8a8271-e09b-55b7-b1a9-7f38159322a4
-- title:
--   Is Sys: pow nsmul eq zero
-- statement:
--   The Is Sys construction uses the pow nsmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PowNsmulEqZero.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PowNsmulEqZero.lean#L46-L51

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime] {A : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module ℤ_[l] (A k)]
  {ρ : ∀ m n : ℕ, A m →+ A n} {S : Submodule ℤ_[l] (∀ k, A k)}
open CrystallineSemistableComparison.Adic.IsSys
variable (hA : IsSys l A ρ)
include hA

theorem CrystallineSemistableComparison.Adic.IsSys.pow_nsmul_eq_zero {k : ℕ} (x : A k) : l ^ k • x = 0 := by sorry
