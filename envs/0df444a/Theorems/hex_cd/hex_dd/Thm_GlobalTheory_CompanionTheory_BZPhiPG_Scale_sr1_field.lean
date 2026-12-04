-- Prove2me | Theorems.hex_cd.hex_dd.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Scale_sr1_field
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Scale.sr1_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:41:05.578471+00:00
-- url     : https://prove2.me/theorems/cddd8acf-d6a0-5a30-9e9a-cf2f7fb49e72
-- title:
--   Scale: sr1 field
-- statement:
--   The Scale construction uses the sr1 field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralLinearChangeModulus.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralLinearChangeModulus.lean#L15-L23

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulVecOfMemTD
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableRangeOneDetUnitElementary
import Definitions.hex_58.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureAdditiveAutomorphismScale
import Definitions.hex_55.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLinearChangeModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Scale

theorem GlobalTheory.CompanionTheory.BZPhiPG.Scale.sr1_field (k : Type) [Field k] : GlobalTheory.HaarLin.HasStableRangeOne k := by sorry
