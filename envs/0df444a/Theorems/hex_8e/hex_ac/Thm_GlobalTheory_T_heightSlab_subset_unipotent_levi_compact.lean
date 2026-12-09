-- Prove2me | Theorems.hex_8e.hex_ac.Thm_GlobalTheory_T_heightSlab_subset_unipotent_levi_compact
-- name    : GlobalTheory.T.heightSlab_subset_unipotent_levi_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:37:21.504853+00:00
-- url     : https://prove2.me/theorems/8eaca6ba-5c8c-5281-b372-0d10a02c587c
-- title:
--   T: height Slab subset unipotent levi compact
-- statement:
--   The T construction uses the height Slab subset unipotent levi compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightSlabSubsetUnipotentLeviCompactStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightSlabSubsetUnipotentLeviCompactStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightSlabSubsetUnipotentLeviCompact
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_f9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightSlabSubsetUnipotentLeviCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heightSlab_subset_unipotent_levi_compact : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), DataJ σ J X Y L a h → ∀ b, IsFlowJ σ J X Y b → ∃ C : Set (GAd σ J), IsCompact C ∧ ∀ g, Real.exp (-1) ≤ h g → h g ≤ 1 → ∃ u ∈ unipRad σ J X, ∃ m ∈ GlobalTheory.StdPar.leviOne σ J X Y {Fin.last r}, ∃ y ∈ C, g = u * m * y := by sorry
