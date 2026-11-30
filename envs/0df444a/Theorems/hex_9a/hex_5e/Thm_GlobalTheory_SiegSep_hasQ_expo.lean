-- Prove2me | Theorems.hex_9a.hex_5e.Thm_GlobalTheory_SiegSep_hasQ_expo
-- name    : GlobalTheory.SiegSep.hasQ_expo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:08:40.981381+00:00
-- url     : https://prove2.me/theorems/9a5e3600-cdbe-5528-9986-a711b66c5440
-- title:
--   Sieg Sep: has Q expo
-- statement:
--   The Sieg Sep construction uses the has Q expo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelInvarianceImpliesCongruence.lean#L19-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelInvarianceImpliesCongruence.lean#L19-L73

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

theorem GlobalTheory.SiegSep.hasQ_expo (c M a b : ℕ) (hM : 0 < M) (ha : a < M) (hadm : admitted c ![(a : ℚ) / M, (b : ℚ) / M]) :
    ∃ A : ℕ → ℂ, HasQ M (fun τ => sg c ![(a : ℚ) / M, (b : ℚ) / M] τ * ee (-((expo c M a : ℂ) / M) * (τ : ℂ))) A ∧
      A 0 ≠ 0 := by sorry
