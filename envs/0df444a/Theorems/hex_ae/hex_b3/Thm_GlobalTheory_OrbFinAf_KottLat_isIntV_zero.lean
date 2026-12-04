-- Prove2me | Theorems.hex_ae.hex_b3.Thm_GlobalTheory_OrbFinAf_KottLat_isIntV_zero
-- name    : GlobalTheory.OrbFinAf.KottLat.isIntV_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:46:52.84168+00:00
-- url     : https://prove2.me/theorems/aeb314ca-fff6-50be-a7a2-7e5a422f78c0
-- title:
--   Kott Lat: is Int V zero
-- statement:
--   The Kott Lat construction uses the is Int V zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelMeanValueNonnegative.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelMeanValueNonnegative.lean#L18-L19

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExp
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompletedTensorMatrixSplitSemilocalStatement
import Definitions.hex_90.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilocalConjugateSameCharpoly
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelMeanValueNonnegative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.KottLat
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.OrbFinAf.KottLat.isIntV_zero (G : HTGroup p) (v : AwayP p) : IsIntV G v 0 := by sorry
