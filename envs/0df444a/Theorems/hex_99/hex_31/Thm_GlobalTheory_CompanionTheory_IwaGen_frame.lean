-- Prove2me | Theorems.hex_99.hex_31.Thm_GlobalTheory_CompanionTheory_IwaGen_frame
-- name    : GlobalTheory.CompanionTheory.IwaGen.frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:45.849757+00:00
-- url     : https://prove2.me/theorems/9931d51e-e6da-5862-92b8-a5e40345f571
-- title:
--   Iwa Gen: frame
-- statement:
--   The Iwa Gen construction uses the frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaOfLinearReductive.lean#L26-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaOfLinearReductive.lean#L26-L60

import Mathlib
import Definitions.hex_ec.hex_e2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_IwasawaUnitaryAdelic_IUAIwa
import Definitions.hex_72.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieAlgebraOfExpLocalStatement
import Definitions.hex_37.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicStabilizerBlockUnitStatement
import Definitions.hex_94.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalExpProductDecompositionStatement
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobalStatement
import Definitions.hex_87.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpBlockTriangularStatement
import Definitions.hex_08.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieAlgebraFunctionCalculusStatement
import Definitions.hex_11.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanDecompositionLieAlgebraStatement
import Definitions.hex_9a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMaximalAbelianHermitianStatement
import Definitions.hex_da.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHermitianSimultaneousDiagStatement
import Definitions.hex_3a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRegularElementAbelianStatement
import Definitions.hex_9a.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerRegularCommutesStatement
import Definitions.hex_55.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AntitoneDiagonalConjugateStatement
import Definitions.hex_2a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaOfLinearReductive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaGen

theorem GlobalTheory.CompanionTheory.IwaGen.frame {n : ℕ} (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ h : Fin n → ℝ, Antitone h ∧
      U * Matrix.diagonal (fun i => (h i : ℂ)) * Uᴴ ∈ 𝔤 ∧
      ∀ Y ∈ 𝔤, Yᴴ = Y → (U * Matrix.diagonal (fun i => (h i : ℂ)) * Uᴴ) * Y = Y * (U * Matrix.diagonal (fun i => (h i : ℂ)) * Uᴴ) →
        (Uᴴ * Y * U).IsDiag := by sorry
