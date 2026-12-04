-- Prove2me | Theorems.hex_67.hex_49.Thm_GlobalTheory_WachRank_exists_lift
-- name    : GlobalTheory.WachRank.exists_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:47:13.007745+00:00
-- url     : https://prove2.me/theorems/67496234-5cd0-5cae-af83-2f49cd5e750f
-- title:
--   Wach Rank: exists lift
-- statement:
--   The Wach Rank construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L117-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L117-L143

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximal
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift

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

theorem GlobalTheory.WachRank.exists_lift {O κ : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing κ] [Nontrivial κ]
    (θ : O⟦X⟧ →+* κ) (h0 : ∀ c ∈ maximalIdeal O, θ (C c) = 0) (hX : IsUnit (θ X)) :
    ∃ θ' : (ResidueField O)⟦X⟧ →+* κ, Function.Injective θ' ∧ ∀ f, θ' (PowerSeries.map (residue O) f) = θ f := by sorry
