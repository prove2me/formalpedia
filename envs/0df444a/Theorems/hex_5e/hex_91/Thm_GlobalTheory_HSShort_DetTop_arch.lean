-- Prove2me | Theorems.hex_5e.hex_91.Thm_GlobalTheory_HSShort_DetTop_arch
-- name    : GlobalTheory.HSShort.DetTop.arch
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:05:21.076373+00:00
-- url     : https://prove2.me/theorems/5e91dd3c-472f-5dff-9b39-ff2da66154b0
-- title:
--   Det Top: arch
-- statement:
--   The Det Top construction uses the arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDegreeGeHeightPolynomialVectorsDet.lean#L39-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDegreeGeHeightPolynomialVectorsDet.lean#L39-L87

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_0b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFrameNormEqZero
import Definitions.hex_9d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffDetMemSpanDetIntegralPolynomialVectorsStatement
import Definitions.hex_9c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHeightSubMeanLeDegreeFullLatticeDetIdealStatement
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HadamardIneqComplexCombinationsBasisStatement
import Definitions.hex_bb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeGeHeightPolynomialVectorsDet
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.DetTop

theorem GlobalTheory.HSShort.DetTop.arch {F V : Type} [Field F] [AddCommGroup V] [Module F V] (nm : HermFam F V) {d : ℕ}
    (b : Module.Basis (Fin d) F V) {B N : ℕ} (hN : 0 < N) (σ : F →+* ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.det ≠ 0) (P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin B × Fin N) F)) (a : Fin B → ℕ)
    (Bd : Fin d → ℝ) (hP : P.det ≠ 0) (hhom : IsMultiHomogeneous a P.det) (hBd : ∀ k, 0 < Bd k)
    (hbd : ∀ k (u : Fin B × Fin N → ℂ), (∀ i, frameNorm A (fun j => u (i, j)) = 1) →
      cnrm nm σ (fun i => eval₂ σ u (P i k)) b ≤ Bd k) :
    blockSphereMean B N (linSubst A (map σ P.det)) ≤
      ∑ k, Real.log (Bd k) - Real.log (nm.gram σ b).det.re / 2 := by sorry
