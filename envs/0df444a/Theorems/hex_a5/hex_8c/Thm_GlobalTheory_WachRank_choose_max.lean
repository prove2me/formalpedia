-- Prove2me | Theorems.hex_a5.hex_8c.Thm_GlobalTheory_WachRank_choose_max
-- name    : GlobalTheory.WachRank.choose_max
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:46:13.635591+00:00
-- url     : https://prove2.me/theorems/a58cc2bc-487f-5faa-b3f9-dcc33f810c88
-- title:
--   Wach Rank: choose max
-- statement:
--   The Wach Rank construction uses the choose max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L68-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L68-L115

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRank

theorem GlobalTheory.WachRank.choose_max {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {n : ℕ} [NeZero n]
    (φ₀ : O⟦X⟧ →ₐ[O] O⟦X⟧) (ι : LetA O n →ₐ[O] R) (φ : R →ₐ[O] R) (I : Ideal O)
    (hφ : ∀ x, ι (letφ φ₀ x) = φ (ι x)) (h1 : (1 : R) ∉ Ideal.map (algebraMap O R) I) (i : ZMod n) :
    ∃ m : Ideal R, m.IsMaximal ∧ Ideal.map (algebraMap O R) I ≤ m ∧ 1 - ι (letE i) ∈ m := by sorry
