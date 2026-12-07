-- Prove2me | Theorems.hex_8c.hex_58.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_par_col_one
-- name    : GlobalTheory.CompanionTheory.RedCov.Simple.par_col_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:39:05.338086+00:00
-- url     : https://prove2.me/theorems/8c58c789-800d-5180-b7cb-1d641b7b4936
-- title:
--   Simple: par col one
-- statement:
--   The Simple construction uses the par col one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionTheoryLowerBound.lean#L92-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionTheoryLowerBound.lean#L92-L104

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_76.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicTensorRationalApproximationStatement
import Definitions.hex_ba.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactHeightLowerBoundStatement
import Definitions.hex_4c.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicBoxCompactStatement
import Definitions.hex_f2.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicNormBoundedStatement
import Definitions.hex_a0.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryLowerBound
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_b8.hex_a0.Thm_PositivityTheory_ThKEst_Sieg_rId_inf
import Theorems.hex_e7.hex_e4.Thm_PositivityTheory_ThKEst_Sieg_rId_snd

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
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' rId_snd rId_inf)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable {X Y : Matrix (Fin n) (Fin (r + 1)) E} {a : (Fin (r + 1) → ℝ) → GAd σ J}

theorem GlobalTheory.CompanionTheory.RedCov.Simple.par_col_one {M : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)} {B : Matrix (Fin (r + 1)) (Fin (r + 1)) (AF F ⊗[F] E)}
    (hB : B.BlockTriangular id) (e : M * adMat F X = adMat F X * B) {j : Fin (r + 1)} (hj : j.val = 1) :
    M *ᵥ ratV F (Xᵀ j) = B 0 j • ratV F (Xᵀ 0) + B j j • ratV F (Xᵀ j) := by sorry
