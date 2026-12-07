-- Prove2me | Theorems.hex_7d.hex_2d.Thm_GlobalTheory_CompanionTheory_ParCocompact_levi_cocompact
-- name    : GlobalTheory.CompanionTheory.ParCocompact.levi_cocompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:39:44.819843+00:00
-- url     : https://prove2.me/theorems/7d2dd58d-3924-585a-bc5a-2374b31545b1
-- title:
--   Par Cocompact: levi cocompact
-- statement:
--   The Par Cocompact construction uses the levi cocompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicRationalCompact.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicRationalCompact.lean#L22-L35

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_6b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentOfIsWittFrame
import Definitions.hex_55.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecompositionStatement
import Definitions.hex_1d.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviNormalizesUnipotentTerStatement
import Definitions.hex_6b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviParabolicIntersectionClosedStatement
import Definitions.hex_09.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalCommutesProjectionFamilyStatement
import Definitions.hex_cc.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLeviMinimalOfCommutesProjectionsStatement
import Definitions.hex_81.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalIdeleHermitianBoundStatement
import Definitions.hex_5d.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFamilyAnisotropicJointStatement
import Definitions.hex_d6.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleBoundOfJointAnisotropicStatement
import Definitions.hex_26.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantClosedSubgroupCompactQuotientStatement
import Definitions.hex_9b.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicRationalCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact

theorem GlobalTheory.CompanionTheory.ParCocompact.levi_cocompact : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∃ C : Set (GAd σ J), IsCompact C ∧ C ⊆ leviMin σ J X Y ∩ minParOne σ J X ∧ ∀ m ∈ leviMin σ J X Y, m ∈ minParOne σ J X → ∃ δ ∈ ratPts σ J, δ ∈ leviMin σ J X Y ∧ ∃ c ∈ C, m = δ * c := by sorry
