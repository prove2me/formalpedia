-- Prove2me | Theorems.hex_7d.hex_2f.Thm_GlobalTheory_MajMul_maj_mul_le
-- name    : GlobalTheory.MajMul.maj_mul_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:26:27.04278+00:00
-- url     : https://prove2.me/theorems/7d2f2840-c077-58ac-a854-dc4e7d3fe0a8
-- title:
--   Maj Mul: maj mul le
-- statement:
--   The Maj Mul construction uses the maj mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixSchwartzMajorantInvMulLe.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixSchwartzMajorantInvMulLe.lean#L13-L35

import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_d4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactBoxOfUnitaryTranslateCompactStatement
import Definitions.hex_41.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixRealSizeLeConstMulOfCompactTranslateStatement
import Definitions.hex_fc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixSchwartzMajorantInvMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MajMul

theorem GlobalTheory.MajMul.maj_mul_le : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (n : ℕ) (Q : Set (GA D V)), IsCompact Q → ∀ K : Set (Mx D V.rank n), IsCompact K → ∃ K' : Set (Mx D V.rank n), IsCompact K' ∧ ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Q, ∀ x : Mx D V.rank n, GlobalTheory.Unf.maj θ K N (HMul.hMul (Formalism.L2.Theta.mt V y⁻¹) x : Mx D V.rank n) ≤ C * GlobalTheory.Unf.maj θ K' N x := by sorry
