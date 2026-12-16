-- Prove2me | Theorems.hex_57.hex_dd.Thm_GlobalTheory_RankTwoTorsion_rank_two_torsion
-- name    : GlobalTheory.RankTwoTorsion.rank_two_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:29.690081+00:00
-- url     : https://prove2.me/theorems/57dde1a2-873a-55cc-bb4a-2226cc007a0d
-- title:
--   Rank Two Torsion: rank two torsion
-- statement:
--   The Rank Two Torsion construction uses the rank two torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankTwoTorsion.lean#L22-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankTwoTorsion.lean#L22-L59

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLiftNumberFieldModuleStatement
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCountLogConcavePrimePowersStatement
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCountMultiplicativePrimePowersStatement
import Definitions.hex_9d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogConcaveMultiplicativeGrowthBoundStatement
import Definitions.hex_39.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTwoGeneratorsModPrimeStatement
import Definitions.hex_dd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTwoGeneratorsGlobalStatement
import Definitions.hex_41.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBasisRelationsDivisibleStatement
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoTorsion
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RankTwoTorsion

theorem GlobalTheory.RankTwoTorsion.rank_two_torsion (F : Type) [Field F] [NumberField F] (M : Type) [AddCommGroup M] [Module (𝓞 F) M]
    (N : ℕ) (hN : 1 ≤ N)
    (h2 : ∀ j : ℕ, Nat.card {x : M // (N ^ j) • x = 0} = (N ^ j) ^ (2 * Module.finrank ℚ F))
    (h3 : ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → (N : 𝓞 F) ∈ 𝔭 → ∃ C : ℕ, ∀ n : ℕ,
      Nat.card {x : M // ∀ a ∈ 𝔭 ^ n, a • x = 0} ≤ C * Ideal.absNorm 𝔭 ^ (2 * n)) :
    ∃ p : Fin 2 → M, (∀ i, N • p i = 0) ∧
      (∀ a b : 𝓞 F, a • p 0 + b • p 1 = 0 → (N : 𝓞 F) ∣ a ∧ (N : 𝓞 F) ∣ b) ∧
      ∀ y : M, N • y = 0 → ∃ a b : 𝓞 F, y = a • p 0 + b • p 1 := by sorry
