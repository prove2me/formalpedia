-- Prove2me | Theorems.hex_c0.hex_e8.Thm_PositivityTheory_Rg_BcB_F_ExponentialIntegralMeasures_adjoin_comm
-- name    : PositivityTheory.Rg.BcB.F.ExponentialIntegralMeasures.adjoin_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:52:26.037198+00:00
-- url     : https://prove2.me/theorems/c0e8d5e6-af21-5353-b85d-bee1d16c7eae
-- title:
--   Exponential Integral Measures: adjoin comm
-- statement:
--   The Exponential Integral Measures construction uses the adjoin comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/PeakTraceBoundHolds.lean#L187-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/PeakTraceBoundHolds.lean#L187-L215

import Mathlib
import Definitions.hex_a5.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PeakTraceBound
import Definitions.hex_d5.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularizedExponentialSum
import Definitions.hex_08.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularizedExponentialSumStatement
import Definitions.hex_5d.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PeakTraceBoundHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.ExponentialIntegralMeasures

theorem PositivityTheory.Rg.BcB.F.ExponentialIntegralMeasures.adjoin_comm {A : Type} [CommRing A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (β : H →L[ℂ] H) (m : ℕ) (hβ : ∀ g, Commute β (R g)) :
    ∀ x ∈ StarAlgebra.adjoin ℂ (Set.range R ∪ {star (β ^ m) * β ^ m}),
      ∀ y ∈ StarAlgebra.adjoin ℂ (Set.range R ∪ {star (β ^ m) * β ^ m}), x * y = y * x := by sorry
