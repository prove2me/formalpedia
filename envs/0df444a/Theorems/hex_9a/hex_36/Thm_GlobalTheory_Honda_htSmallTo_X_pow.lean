-- Prove2me | Theorems.hex_9a.hex_36.Thm_GlobalTheory_Honda_htSmallTo_X_pow
-- name    : GlobalTheory.Honda.htSmallTo_X_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:28:51.466826+00:00
-- url     : https://prove2.me/theorems/9a36bbb3-8706-5a83-920d-400d48aa18da
-- title:
--   Honda: ht Small To X pow
-- statement:
--   The Honda construction uses the ht Small To X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicationSeriesUnitCoeffNormLe.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicationSeriesUnitCoeffNormLe.lean#L68-L72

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

theorem GlobalTheory.Honda.htSmallTo_X_pow (k : ℕ) : HtSmallTo 0 ((X : K⟦X⟧) ^ k) := by sorry
