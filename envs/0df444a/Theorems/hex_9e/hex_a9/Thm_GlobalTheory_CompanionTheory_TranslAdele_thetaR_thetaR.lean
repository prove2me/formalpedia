-- Prove2me | Theorems.hex_9e.hex_a9.Thm_GlobalTheory_CompanionTheory_TranslAdele_thetaR_thetaR
-- name    : GlobalTheory.CompanionTheory.TranslAdele.thetaR_thetaR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:38:03.027485+00:00
-- url     : https://prove2.me/theorems/9ea9d6b0-d3d0-5a1e-b71e-73bd5dfa2e0f
-- title:
--   Transl Adele: theta R theta R
-- statement:
--   The Transl Adele construction uses the theta R theta R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsScalarOfCentral.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsScalarOfCentral.lean#L12-L17

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsScalarOfCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TranslAdele

theorem GlobalTheory.CompanionTheory.TranslAdele.thetaR_thetaR {A : Type} [CommRing A] (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) (n : ℕ)
    (g : GL (Fin n) A) : thetaR σ n (thetaR σ n g) = g := by sorry
