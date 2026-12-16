-- Prove2me | Theorems.hex_7c.hex_ad.Thm_GlobalTheory_T_eq_zero_of_inv_nat_smul_mem_discrete_submodule
-- name    : GlobalTheory.T.eq_zero_of_inv_nat_smul_mem_discrete_submodule
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:37:50.392977+00:00
-- url     : https://prove2.me/theorems/7cadfd4b-178f-574a-ac02-5baa3ed25e7e
-- title:
--   T: eq zero of inv nat smul mem discrete submodule
-- statement:
--   The T construction uses the eq zero of inv nat smul mem discrete submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfInvNatSmulMemDiscreteSubmoduleStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfInvNatSmulMemDiscreteSubmoduleStatement.lean#L11-L12

import Mathlib
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfInvNatSmulMemDiscreteSubmodule
import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_80.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfInvNatSmulMemDiscreteSubmoduleStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_zero_of_inv_nat_smul_mem_discrete_submodule : ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)), DiscreteTopology Λ → ∀ d : Fin g → ℂ, (∀ k : ℕ, 0 < k → (k : ℂ)⁻¹ • d ∈ Λ) → d = 0 := by sorry
