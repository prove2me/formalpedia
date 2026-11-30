-- Prove2me | Theorems.hex_d2.hex_10.Thm_GlobalTheory_RootInt_intSer_mul
-- name    : GlobalTheory.RootInt.intSer_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:51:42.00969+00:00
-- url     : https://prove2.me/theorems/d210d1b4-0ae0-4fcd-a52d-7889e30a4d8a
-- title:
--   Root Int: int Ser mul
-- statement:
--   The Root Int construction uses the int Ser mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesCoeffNormLeOneRootCoprimePadic.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesCoeffNormLeOneRootCoprimePadic.lean#L10-L16

import Mathlib
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_2c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesCoeffNormLeOneRootCoprimePadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.RootInt
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.RootInt.intSer_mul {f g : PowerSeries K} (hf : GlobalTheory.EvenTheta.IntSer f) (hg : GlobalTheory.EvenTheta.IntSer g) :
    GlobalTheory.EvenTheta.IntSer (f * g) := by sorry
