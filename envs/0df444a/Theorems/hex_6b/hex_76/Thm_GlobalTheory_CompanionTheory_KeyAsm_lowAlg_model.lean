-- Prove2me | Theorems.hex_6b.hex_76.Thm_GlobalTheory_CompanionTheory_KeyAsm_lowAlg_model
-- name    : GlobalTheory.CompanionTheory.KeyAsm.lowAlg_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:37.531424+00:00
-- url     : https://prove2.me/theorems/6b76de1c-3d09-5ae4-8448-b5b9671df768
-- title:
--   Key Asm: low Alg model
-- statement:
--   The Key Asm construction uses the low Alg model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean#L111-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean#L111-L151

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.KeyAsm.lowAlg_model (hL : LowAlg) (hH : HolFacts) (μ : Fin n → ℤ) (η : Fin n → ℝ)
    {B : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hB : B ∈ Submodule.span ℂ (Set.range fun w : List (Fin n × Fin n) => lw w (PhiO μ)))
    (hw : ∀ c, lop (Matrix.single c c 1) B = (η c : ℂ) • B) (h0 : B ≠ 0) :
    InCone (fun a => ((μ a : ℤ) : ℝ)) η ∧ (η = (fun a => ((μ a : ℤ) : ℝ)) → ∃ c : ℂ, B = c • PhiO μ) := by sorry
