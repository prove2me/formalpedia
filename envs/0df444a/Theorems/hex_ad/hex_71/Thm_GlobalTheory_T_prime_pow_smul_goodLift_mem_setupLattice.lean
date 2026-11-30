-- Prove2me | Theorems.hex_ad.hex_71.Thm_GlobalTheory_T_prime_pow_smul_goodLift_mem_setupLattice
-- name    : GlobalTheory.T.prime_pow_smul_goodLift_mem_setupLattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:32:27.558131+00:00
-- url     : https://prove2.me/theorems/ad7122ea-8d91-522e-97b9-3949c744f6cd
-- title:
--   T: prime pow smul good Lift mem setup Lattice
-- statement:
--   The T construction uses the prime pow smul good Lift mem setup Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimePowSmulGoodLiftMemSetupLatticeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimePowSmulGoodLiftMemSetupLatticeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_23.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimePowSmulGoodLiftMemSetupLattice
import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_ca.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimePowSmulGoodLiftMemSetupLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prime_pow_smul_goodLift_mem_setupLattice : ∀ (g : ℕ) (S : JMB.Setup g) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (N₀ n : ℕ), S.Ok → ∀ y ∈ AddSubgroup.closure {y : Fin g → ℂ | ∃ κ ∈ JMB.OK S.d, ‖JMB.lamA lam ((starRingEnd ℂ) κ)‖ ≤ (p : ℝ) ^ (-(2 * n : ℤ)) ∧ ∃ x ∈ S.La, y = (κ * (N₀ : ℂ) / (p : ℂ) ^ n) • x}, ((p : ℂ) ^ n) • y ∈ S.La := by sorry
