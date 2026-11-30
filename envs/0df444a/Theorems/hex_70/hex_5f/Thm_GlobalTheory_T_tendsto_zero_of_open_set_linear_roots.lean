-- Prove2me | Theorems.hex_70.hex_5f.Thm_GlobalTheory_T_tendsto_zero_of_open_set_linear_roots
-- name    : GlobalTheory.T.tendsto_zero_of_open_set_linear_roots
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:37:01.625411+00:00
-- url     : https://prove2.me/theorems/705f3b46-d679-4652-9c5c-b89baed39456
-- title:
--   T: tendsto zero of open set linear roots
-- statement:
--   The T construction uses the tendsto zero of open set linear roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoZeroOfOpenSetLinearRootsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoZeroOfOpenSetLinearRootsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoZeroOfOpenSetLinearRoots
import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_92.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoZeroOfOpenSetLinearRootsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_zero_of_open_set_linear_roots : ∀ {α : Type} (l : Filter α) {ι : Type} [Fintype ι] {N : ℕ} (Λ : α → MvPolynomial (ι × Fin N) ℝ →ₗ[ℝ] ℝ) (d : ℕ) (U : Set (ι → Fin N → ℝ)), IsOpen U → U.Nonempty → (∀ u ∈ U, Tendsto (fun a => Λ a (linRoot u ^ d)) l (𝓝 0)) → ∀ v : ι → Fin N → ℝ, Tendsto (fun a => Λ a (linRoot v ^ d)) l (𝓝 0) := by sorry
