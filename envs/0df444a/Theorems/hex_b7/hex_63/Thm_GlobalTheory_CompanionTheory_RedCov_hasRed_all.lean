-- Prove2me | Theorems.hex_b7.hex_63.Thm_GlobalTheory_CompanionTheory_RedCov_hasRed_all
-- name    : GlobalTheory.CompanionTheory.RedCov.hasRed_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:04.725142+00:00
-- url     : https://prove2.me/theorems/b763d145-876d-51e4-9807-f0c16e53d6f0
-- title:
--   Red Cov: has Red all
-- statement:
--   The Red Cov construction uses the has Red all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitarySiegelDomainExists.lean#L171-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitarySiegelDomainExists.lean#L171-L175

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_8c.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaStatement
import Definitions.hex_78.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicRationalCompactStatement
import Definitions.hex_ef.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRankStatement
import Definitions.hex_08.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitarySendsIsotropicStatement
import Definitions.hex_f5.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitaryWittExtensionStatement
import Definitions.hex_22.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicScalesIsotropicStatement
import Definitions.hex_d2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNearMinimalVectorStatement
import Definitions.hex_2b.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryHeightBoundStatement
import Definitions.hex_e3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryLowerBoundStatement
import Definitions.hex_c3.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySiegelDomainExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory.CompanionTheory.RedCov
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.CompanionTheory.RedCov.hasRed_all (h : IsCMExt F E σ) (r : ℕ) : ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (X Y : Matrix (Fin n) (Fin r) E),
    IsHermND σ J → IsWittFrame σ J X Y → HasRed σ J X Y := by sorry
