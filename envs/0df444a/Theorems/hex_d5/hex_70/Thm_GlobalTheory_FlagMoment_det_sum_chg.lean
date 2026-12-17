-- Prove2me | Theorems.hex_d5.hex_70.Thm_GlobalTheory_FlagMoment_det_sum_chg
-- name    : GlobalTheory.FlagMoment.det_sum_chg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:03:58.81952+00:00
-- url     : https://prove2.me/theorems/d570330f-c8e4-56a9-a504-afabbf56fe8e
-- title:
--   Flag Moment: det sum chg
-- statement:
--   The Flag Moment construction uses the det sum chg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeIntegralDensity.lean#L314-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeIntegralDensity.lean#L314-L341

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_e9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTriangularFactorUnique
import Definitions.hex_5a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadingMinorsUnipotentMul
import Definitions.hex_f6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTriangularConjugateEqDiagonalRatio
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsNonzeroAeStatement
import Definitions.hex_a2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionDifferentiableStatement
import Definitions.hex_1e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaJacobianDeterminantStatement
import Definitions.hex_7d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearTraceFormulaStatement
import Definitions.hex_ff.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalEntryConjugateStatement
import Definitions.hex_94.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityOfTriangularStatement
import Definitions.hex_83.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDensitySymmetricStatement
import Definitions.hex_e6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeIntegralDensity
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens theta)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMoment
variable {m : ℕ}

theorem GlobalTheory.FlagMoment.det_sum_chg {n D r : ℕ} (ε : Fin D ≃ Fin n ⊕ Low r) (J : Matrix (Fin D) (Fin D) ℂ)
    (M : Option (Fin r) → Matrix (Fin n) (Fin n) ℂ) (a : Option (Fin r) → ℂ)
    (H : Option (Fin r) → Matrix (Fin D) (Fin D) ℂ)
    (h₀ : H none = chg J ((fromBlocks (M none) 0 0 (0 : Matrix (Low r) (Low r) ℂ)).submatrix ε ε))
    (h₁ : ∀ i, H (some i) = chg J ((fromBlocks (M (some i)) 0 0 (diagonal fun s : Low r =>
      ((if i = s.1.1 then 1 else 0) - if i = s.1.2 then 1 else 0 : ℂ))).submatrix ε ε)) :
    (∑ o, a o • H o).det = ((‖J.det‖ ^ 2 : ℝ) : ℂ) * ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((∏ k, ∑ o, a o * M o (σ k) k) * ∏ s : Low r, (a (some s.1.1) - a (some s.1.2))) := by sorry
