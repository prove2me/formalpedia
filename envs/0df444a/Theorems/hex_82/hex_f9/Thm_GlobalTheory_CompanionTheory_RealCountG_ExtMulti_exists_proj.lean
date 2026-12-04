-- Prove2me | Theorems.hex_82.hex_f9.Thm_GlobalTheory_CompanionTheory_RealCountG_ExtMulti_exists_proj
-- name    : GlobalTheory.CompanionTheory.RealCountG.ExtMulti.exists_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:25:41.856795+00:00
-- url     : https://prove2.me/theorems/82f9b1c0-eb0c-5fcd-8245-6289743e7350
-- title:
--   Ext Multi: exists proj
-- statement:
--   The Ext Multi construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvariantExtending.lean#L99-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvariantExtending.lean#L99-L129

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_84.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieActionStatement
import Definitions.hex_48.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightTensorDecompositionStatement
import Definitions.hex_ab.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeUnitaryActionStatement
import Definitions.hex_7b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantExtending
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_79.hex_c9.Thm_GlobalTheory_LowKProj_exists_proj
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.ExtMulti
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.CompanionTheory.RealCountG.ExtMulti.exists_proj [FiniteDimensional ℂ H] {D : Fin n → Fin n → Module.End ℂ H} (hD : Formalism.REAL.GlRel D)
    (hU : ∀ a b (x y : H), ⟪D a b x, y⟫_ℂ = ⟪x, D b a y⟫_ℂ) {S : Submodule ℂ H} {μ : Fin n → ℝ}
    (hS : ∀ x ∈ S, Formalism.REAL.KHighest (fun _ => true) D μ x) :
    ∃ P : H →ₗ[ℂ] H, (∀ a b w, P (D a b w) = D a b (P w)) ∧ (∀ x ∈ S, P x = x) ∧
      ∀ ν, ν ≠ μ → ∀ y, Formalism.REAL.KHighest (fun _ => true) D ν y → P y = 0 := by sorry
