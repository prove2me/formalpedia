-- Prove2me | Theorems.hex_af.hex_63.Thm_GlobalTheory_T_exists_maximalIdeal_smul_mem_of_lt_of_relIndex_ne_zero
-- name    : GlobalTheory.T.exists_maximalIdeal_smul_mem_of_lt_of_relIndex_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:57:35.448782+00:00
-- url     : https://prove2.me/theorems/af637aea-d62b-516e-a257-b012ad380962
-- title:
--   T: exists maximal Ideal smul mem of lt of rel Index ne zero
-- statement:
--   The T construction uses the exists maximal Ideal smul mem of lt of rel Index ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxIdealSmulMemOfLtOfRelIndexNeZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxIdealSmulMemOfLtOfRelIndexNeZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxIdealSmulMemOfLtOfRelIndexNeZero
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_55.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxIdealSmulMemOfLtOfRelIndexNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_maximalIdeal_smul_mem_of_lt_of_relIndex_ne_zero : ∀ (F V : Type) [Field F] [NumberField F] [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (N₀ N : Submodule (𝓞 F) V), N₀ < N → N₀.toAddSubgroup.relIndex N.toAddSubgroup ≠ 0 → ∃ (u : V) (p : Ideal (𝓞 F)), p.IsMaximal ∧ u ∈ N ∧ u ∉ N₀ ∧ ∀ π ∈ p, π • u ∈ N₀ := by sorry
