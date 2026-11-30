-- Prove2me | Theorems.hex_8e.hex_76.Thm_GlobalTheory_SiegSep_exp_siegel_ord
-- name    : GlobalTheory.SiegSep.exp_siegel_ord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:08:40.909127+00:00
-- url     : https://prove2.me/theorems/8e76211f-9388-51c9-bcfb-5f8823cac48b
-- title:
--   Sieg Sep: exp siegel ord
-- statement:
--   The Sieg Sep construction uses the exp siegel ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelInvarianceImpliesCongruence.lean#L100-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelInvarianceImpliesCongruence.lean#L100-L160

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2Action
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruence
import Theorems.hex_f8.hex_25.Thm_GlobalTheory_Sieg_Per_expo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.SiegSep
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ

theorem GlobalTheory.SiegSep.exp_siegel_ord {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Tower Ω ε)
    (c M a b : ℕ) (hM : 0 < M) (ha : a < M) (hadm : admitted c ![(a : ℚ) / M, (b : ℚ) / M]) :
    (T.exp (siegel T c ![(a : ℚ) / M, (b : ℚ) / M])).coeff ((expo c M a : ℚ) / M) ≠ 0 ∧
    ∀ r : ℚ, (T.exp (siegel T c ![(a : ℚ) / M, (b : ℚ) / M])).coeff r ≠ 0 → (expo c M a : ℚ) / M ≤ r := by sorry
