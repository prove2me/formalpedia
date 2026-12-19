-- Prove2me | Theorems.hex_c6.hex_6b.Thm_GlobalTheory_T_norm_gaussSumModPrimePower_le_half_power
-- name    : GlobalTheory.T.norm_gaussSumModPrimePower_le_half_power
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:06:58.419526+00:00
-- url     : https://prove2.me/theorems/c66b33c9-6900-5af2-b784-c6c37727c698
-- title:
--   T: norm gauss Sum Mod Prime Power le half power
-- statement:
--   The T construction uses the norm gauss Sum Mod Prime Power le half power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormGaussSumModPrimePowerLeHalfPowerStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormGaussSumModPrimePowerLeHalfPowerStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormGaussSumModPrimePowerLeHalfPower
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_1b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormGaussSumModPrimePowerLeHalfPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_gaussSumModPrimePower_le_half_power : ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (z : Qbar l) (ψ : DirichletCharacter (Qbar l) (l ^ m)), z ^ (l ^ m) = 1 → ‖gSum m z ψ‖ ≤ ‖(l : Qbar l) ^ (m / 2)‖ := by sorry
