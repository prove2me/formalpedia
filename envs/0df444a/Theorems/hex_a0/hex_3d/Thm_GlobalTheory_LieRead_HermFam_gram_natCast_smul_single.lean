-- Prove2me | Theorems.hex_a0.hex_3d.Thm_GlobalTheory_LieRead_HermFam_gram_natCast_smul_single
-- name    : GlobalTheory.LieRead.HermFam.gram_natCast_smul_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:46:29.807122+00:00
-- url     : https://prove2.me/theorems/a03d5f71-0152-53dd-a75d-c635656bad3c
-- title:
--   Herm Fam: gram nat Cast smul single
-- statement:
--   The Herm Fam construction uses the gram nat Cast smul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDegreeAdelicSum.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDegreeAdelicSum.lean#L56-L62

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_07.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticeContainsScaledBasisStatement
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledStandardLatticePadicSumStatement
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDetStatement
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticePrimeToPBasisStatement
import Definitions.hex_11.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingCompareStatement
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormulaStatement
import Definitions.hex_ad.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatLogEqLogStatement
import Definitions.hex_4e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDegreeAdelicSum
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieRead

theorem GlobalTheory.LieRead.HermFam.gram_natCast_smul_single {K : Type} [Field K] {g : ℕ} (h : HermFam K (Fin g → K)) (σ : K →+* ℂ) (D : ℕ) :
    h.gram σ (fun k => (D : K) • (Pi.single k 1 : Fin g → K)) =
      ((D : ℂ) ^ 2) • h.gram σ (fun k => (Pi.single k 1 : Fin g → K)) := by sorry
