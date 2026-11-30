-- Prove2me | Theorems.hex_95.hex_3d.Thm_GlobalTheory_T_derivation_dividedPowerFiltration_succ_le
-- name    : GlobalTheory.T.derivation_dividedPowerFiltration_succ_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:03:33.152573+00:00
-- url     : https://prove2.me/theorems/953dccd6-e4dd-5058-be62-5fb101f23bbb
-- title:
--   T: derivation divided Power Filtration succ le
-- statement:
--   The T construction uses the derivation divided Power Filtration succ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationDividedPowerFiltrationSuccLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationDividedPowerFiltrationSuccLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLe
import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.derivation_dividedPowerFiltration_succ_le : ∀ (R B M : Type) [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M] (J : Ideal B) (δ : DividedPowers J) (D : Derivation R B M) (N₀ : Submodule B M), (∀ n, ∀ a ∈ J, D (δ.dpow (n + 1) a) - δ.dpow n a • D a ∈ N₀) → ∀ N, ∀ x ∈ fil δ (N + 1), D x ∈ fil δ N • (⊤ : Submodule B M) ⊔ N₀ := by sorry
