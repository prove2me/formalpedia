-- Prove2me | Theorems.hex_b7.hex_78.Thm_GlobalTheory_WinLift_Top_c_cmpG
-- name    : GlobalTheory.WinLift.Top.c_cmpG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:09.871957+00:00
-- url     : https://prove2.me/theorems/b778c5e5-79f1-57b7-9b27-b83595392c56
-- title:
--   Top: c cmp G
-- statement:
--   The Top construction uses the c cmp G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WindowLiftToFontaineAinfMatrices.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WindowLiftToFontaineAinfMatrices.lean#L47-L47

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePadicOfFrobeniusEigenAinf
import Definitions.hex_24.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusXiEqPMulUnitStatement
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfFrameLiftTwistedFrobeniusStatement
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_84.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTauStatement
import Definitions.hex_6f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameInvariantEqZeroOfTauDvdStatement
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdFrobXiSub
import Definitions.hex_11.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMatrixLiftModTauAinfStatement
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentInvTransposeBlockFrobeniusAinfOfFrameStatement
import Definitions.hex_77.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentBlockFrobeniusXiAinfOfFrameBlockPStatement
import Definitions.hex_20.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSolutionOfApproxModPhiXiMuStatement
import Definitions.hex_80.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdLiftOfFrameMatrixEquationStatement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftSolvesModFrobXiMuStatement
import Definitions.hex_44.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeLiftSolvesModFrobXiMuStatement
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobXiEigenvectorEqOfFrameImageEqStatement
import Definitions.hex_4a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrameSolutionCongrEqTransposeMulStatement
import Definitions.hex_bc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrameSolutionMulCongrGmTransposeStatement
import Definitions.hex_88.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WindowLiftToFontaineAinfMatrices
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WinLift GlobalTheory.WinLift.Top

theorem GlobalTheory.WinLift.Top.c_cmpG : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (d k h : ℕ) (U U' X : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B) (u l : F.B) (Gm : Matrix (Fin h) (Fin d ⊕ Fin k) F.B) (W : Matrix (Fin d ⊕ Fin k) (Fin h) F.B), IsUnit U → IsNil F.θ F.σ (U.transpose⁻¹ * blk d k 1 (p : F.B)) → IsNil F.θ F.σ (U * blk d k (p : F.B) 1) → F.τ ∣ u - 1 → X * (U' * blk d k (p : F.B) 1) = U * blk d k (p : F.B) 1 * X.map F.σ → (∀ i j, F.τ ∣ X i j - (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B) i j) → F.σ l = u * l → F.τ ∣ l - 1 → U * blk d k (p : F.B) 1 * Gm.transpose.map F.σ = (p : F.B) • Gm.transpose → U' * blk d k (p : F.B) 1 * W.map F.σ = ((p : F.B) * u) • W → (∀ i m, F.τ ∣ W i m - Gm m i) → X * W = l • Gm.transpose := by sorry
