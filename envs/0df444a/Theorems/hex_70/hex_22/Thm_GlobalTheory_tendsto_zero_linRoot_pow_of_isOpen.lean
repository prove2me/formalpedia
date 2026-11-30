-- Prove2me | Theorems.hex_70.hex_22.Thm_GlobalTheory_tendsto_zero_linRoot_pow_of_isOpen
-- name    : GlobalTheory.tendsto_zero_linRoot_pow_of_isOpen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:18.606751+00:00
-- url     : https://prove2.me/theorems/70223b40-0e32-4154-9c7a-44dbcdf8b8c9
-- title:
--   Global Theory: tendsto zero lin Root pow of is Open
-- statement:
--   The Global Theory construction uses the tendsto zero lin Root pow of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoZeroOfOpenSetLinearRoots.lean#L22-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoZeroOfOpenSetLinearRoots.lean#L22-L59

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_f0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoZeroOfOpenSetLinearRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Filter Topology
open GlobalTheory

theorem GlobalTheory.tendsto_zero_linRoot_pow_of_isOpen {α : Type} (l : Filter α) {ι : Type} [Fintype ι]
    {N : ℕ} (Λ : α → MvPolynomial (ι × Fin N) ℝ →ₗ[ℝ] ℝ) (d : ℕ) (U : Set (ι → Fin N → ℝ))
    (hU : IsOpen U) (hne : U.Nonempty)
    (hlim : ∀ u ∈ U, Tendsto (fun a => Λ a (linRoot u ^ d)) l (𝓝 0))
    (v : ι → Fin N → ℝ) : Tendsto (fun a => Λ a (linRoot v ^ d)) l (𝓝 0) := by sorry
