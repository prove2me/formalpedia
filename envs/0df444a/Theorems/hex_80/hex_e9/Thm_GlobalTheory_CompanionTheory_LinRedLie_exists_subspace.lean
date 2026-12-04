-- Prove2me | Theorems.hex_80.hex_e9.Thm_GlobalTheory_CompanionTheory_LinRedLie_exists_subspace
-- name    : GlobalTheory.CompanionTheory.LinRedLie.exists_subspace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:34.412162+00:00
-- url     : https://prove2.me/theorems/80e9f2d6-437c-5658-b7d2-03b1c5f13f76
-- title:
--   Lin Red Lie: exists subspace
-- statement:
--   The Lin Red Lie construction uses the exists subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieAlgebraOfExpLocal.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieAlgebraOfExpLocal.lean#L29-L35

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_8f.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsClosedMatrixGroupImage
import Definitions.hex_f1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieAlgebraOfExpLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRedLie
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}
open scoped Matrix.Norms.L2Operator

theorem GlobalTheory.CompanionTheory.LinRedLie.exists_subspace (hG : GlobalTheory.LinRed.IsLinRed G) :
    ∃ 𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ 𝔤, NormedSpace.exp X ∈ G) ∧
      ∃ U : Set (Matrix (Fin n) (Fin n) ℂ), IsOpen U ∧ (0 : Matrix (Fin n) (Fin n) ℂ) ∈ U ∧
        ∀ X ∈ U, NormedSpace.exp X ∈ G → X ∈ 𝔤 := by sorry
