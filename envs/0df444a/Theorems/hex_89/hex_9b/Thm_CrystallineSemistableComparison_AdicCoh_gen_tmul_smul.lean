-- Prove2me | Theorems.hex_89.hex_9b.Thm_CrystallineSemistableComparison_AdicCoh_gen_tmul_smul
-- name    : CrystallineSemistableComparison.AdicCoh.gen_tmul_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:24.992313+00:00
-- url     : https://prove2.me/theorems/899b89a2-21af-5020-8536-00f91a9b9890
-- title:
--   Adic Coh: gen tmul smul
-- statement:
--   The Adic Coh construction uses the gen tmul smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TmulEqSmulToV.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TmulEqSmulToV.lean#L16-L18

import Mathlib
import Definitions.hex_58.hex_33.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupLZeroRight
import Definitions.hex_df.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowMonoTors
import Definitions.hex_45.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TmulEqSmulToV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.AdicCoh.gen_tmul_smul {N : Type*} [AddCommGroup N] [Module ℤ_[l] N] (a : ℤ_[l]) (y : N) :
    (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (a • y) = algebraMap ℤ_[l] ℚ_[l] a • ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] y) := by sorry
