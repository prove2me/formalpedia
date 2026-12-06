-- Prove2me | Theorems.hex_8c.hex_61.Thm_GlobalTheory_CompanionTheory_SiegelFrame_hasSum_cos
-- name    : GlobalTheory.CompanionTheory.SiegelFrame.hasSum_cos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:56:49.519301+00:00
-- url     : https://prove2.me/theorems/8c61d8d7-4582-57ad-b324-896fcedce638
-- title:
--   Siegel Frame: has Sum cos
-- statement:
--   The Siegel Frame construction uses the has Sum cos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinMultiplicativity.lean#L87-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinMultiplicativity.lean#L87-L127

import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Definitions.hex_d7.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDerivFamily
import Definitions.hex_8e.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecompositionStatement
import Definitions.hex_ea.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactFrameEquivStatement
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicIffFrameParabolicStatement
import Definitions.hex_59.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetParabolicFrameStatement
import Definitions.hex_9b.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinMultiplicativity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelFrame
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis

theorem GlobalTheory.CompanionTheory.SiegelFrame.hasSum_cos {G U X : Type} [Group G] [Group U] [AddCommMonoid X] [TopologicalSpace X] (Φ : G ≃* U)
    (Γ P : Subgroup G) (Γ' P' : Subgroup U) (hΓ : ∀ x, x ∈ Γ ↔ Φ x ∈ Γ') (hP : ∀ x, x ∈ P ↔ Φ x ∈ P') (T : U → X)
    (hT : ∀ γ ∈ Γ', γ ∈ P' → ∀ y, T (γ * y) = T y) (y : U) (S : X)
    (h : HasSum (fun q : Cos P' Γ' => T (rep q * y)) S) :
    HasSum (fun q : Cos P Γ => T (Φ (rep q) * y)) S := by sorry
