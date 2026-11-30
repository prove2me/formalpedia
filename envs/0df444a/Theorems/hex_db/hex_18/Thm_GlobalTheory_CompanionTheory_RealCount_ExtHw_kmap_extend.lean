-- Prove2me | Theorems.hex_db.hex_18.Thm_GlobalTheory_CompanionTheory_RealCount_ExtHw_kmap_extend
-- name    : GlobalTheory.CompanionTheory.RealCount.ExtHw.kmap_extend
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:04:06.380132+00:00
-- url     : https://prove2.me/theorems/db18b9ef-0fe1-5583-a819-2361ae71fc5f
-- title:
--   Ext Hw: kmap extend
-- statement:
--   The Ext Hw construction uses the kmap extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightTensorDecomposition.lean#L42-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightTensorDecomposition.lean#L42-L122

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_4f.hex_62.Def_Development_AutomorphicSpectrum_Definitions_JetCones_SymCapRev
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_a0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_EvFirst
import Definitions.hex_51.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_GraphExtend
import Definitions.hex_d6.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.ExtHw

theorem GlobalTheory.CompanionTheory.RealCount.ExtHw.kmap_extend : ∀ {n : ℕ} (H V : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] (D : Fin n → Fin n → Module.End ℂ H) (D' : Fin n → Fin n → Module.End ℂ V) (μ : Fin n → ℝ), Formalism.REAL.GlRel D → Formalism.REAL.GlRel D' → (∀ a b (x y : H), ⟪D a b x, y⟫_ℂ = ⟪x, D b a y⟫_ℂ) → (∀ a b (x y : V), ⟪D' a b x, y⟫_ℂ = ⟪x, D' b a y⟫_ℂ) → ∀ Hs : Submodule ℂ H, (∀ x ∈ Hs, Formalism.REAL.KHighest (fun _ => true) D μ x) → ∀ f : Hs →ₗ[ℂ] V, (∀ x, Formalism.REAL.KHighest (fun _ => true) D' μ (f x)) → ∃ T : H →ₗ[ℂ] V, (∀ x : Hs, T x = f x) ∧ ∀ a b w, T (D a b w) = D' a b (T w) := by sorry
