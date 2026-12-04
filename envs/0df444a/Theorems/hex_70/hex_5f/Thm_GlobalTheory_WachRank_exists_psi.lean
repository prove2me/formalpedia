-- Prove2me | Theorems.hex_70.hex_5f.Thm_GlobalTheory_WachRank_exists_psi
-- name    : GlobalTheory.WachRank.exists_psi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:47:09.522076+00:00
-- url     : https://prove2.me/theorems/705f9900-31c5-58bd-851b-9c87904ec129
-- title:
--   Wach Rank: exists psi
-- statement:
--   The Wach Rank construction uses the exists psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L145-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L145-L181

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.WachRank.exists_psi (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) {O R : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [CommRing R] [Algebra O R] {n : ℕ}
    (ι : LetA O n →ₐ[O] R) (m : Ideal R) (hm : m.IsMaximal) (hmO : Ideal.map (algebraMap O R) (maximalIdeal O) ≤ m)
    (i : ZMod n) (hi : 1 - ι (letE i) ∈ m) (hπ : IsUnit (ι letπ)) :
    ∃ ψ : (ResidueField O)⟦X⟧ →+* R ⧸ m, Function.Injective ψ ∧
      (∀ y : ZMod n → O⟦X⟧, Ideal.Quotient.mk m (ι (fun j => inc l O (y j))) =
        ψ (PowerSeries.map (residue O) (y i))) ∧
      ∀ c : O, Ideal.Quotient.mk m (algebraMap O R c) = ψ (C (residue O c)) := by sorry
