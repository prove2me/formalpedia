-- Prove2me | Theorems.hex_72.hex_b0.Thm_GlobalTheory_CompanionTheory_RealCountG_ExtMulti_exists_multi
-- name    : GlobalTheory.CompanionTheory.RealCountG.ExtMulti.exists_multi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:25:35.943936+00:00
-- url     : https://prove2.me/theorems/72b06238-905f-5527-bf8a-a7e6276a7917
-- title:
--   Ext Multi: exists multi
-- statement:
--   The Ext Multi construction uses the exists multi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvariantExtending.lean#L131-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvariantExtending.lean#L131-L150

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_84.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieActionStatement
import Definitions.hex_48.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightTensorDecompositionStatement
import Definitions.hex_ab.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeUnitaryActionStatement
import Definitions.hex_7b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantExtending
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.CompanionTheory.RealCountG.ExtMulti.exists_multi {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (D : Fin n → Fin n → Module.End ℂ H)
    (D' : Fin n → Fin n → Module.End ℂ V) (hD : Formalism.REAL.GlRel D) (hD' : Formalism.REAL.GlRel D')
    (hU : ∀ a b (x y : H), ⟪D a b x, y⟫_ℂ = ⟪x, D b a y⟫_ℂ) (hU' : ∀ a b (x y : V), ⟪D' a b x, y⟫_ℂ = ⟪x, D' b a y⟫_ℂ)
    {ι : Type} (M : Finset ι) (wt : ι → Fin n → ℝ) (hwt : Function.Injective wt) (Hs : ι → Submodule ℂ H)
    (hHs : ∀ i, ∀ x ∈ Hs i, Formalism.REAL.KHighest (fun _ => true) D (wt i) x) (f : ∀ i, Hs i →ₗ[ℂ] V)
    (hf : ∀ i x, Formalism.REAL.KHighest (fun _ => true) D' (wt i) (f i x)) :
    ∃ T : H →ₗ[ℂ] V, (∀ i ∈ M, ∀ x : Hs i, T x = f i x) ∧ ∀ a b w, T (D a b w) = D' a b (T w) := by sorry
