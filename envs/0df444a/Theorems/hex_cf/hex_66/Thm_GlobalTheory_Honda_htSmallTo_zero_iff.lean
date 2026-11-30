-- Prove2me | Theorems.hex_cf.hex_66.Thm_GlobalTheory_Honda_htSmallTo_zero_iff
-- name    : GlobalTheory.Honda.htSmallTo_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:28:36.252264+00:00
-- url     : https://prove2.me/theorems/cf6697e8-f86e-49fc-8c9c-be4a3459af55
-- title:
--   Honda: ht Small To zero iff
-- statement:
--   The Honda construction uses the ht Small To zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicationSeriesUnitCoeffNormLe.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicationSeriesUnitCoeffNormLe.lean#L54-L55

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_0b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicationSeriesUnitCoeffNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Honda
open PowerSeries
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.Honda.htSmallTo_zero_iff (f : K⟦X⟧) : HtSmallTo 0 f ↔ CoefLe 1 f := by sorry
