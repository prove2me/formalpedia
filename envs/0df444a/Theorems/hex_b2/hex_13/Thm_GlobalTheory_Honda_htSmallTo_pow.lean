-- Prove2me | Theorems.hex_b2.hex_13.Thm_GlobalTheory_Honda_htSmallTo_pow
-- name    : GlobalTheory.Honda.htSmallTo_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:28:40.725547+00:00
-- url     : https://prove2.me/theorems/b2134d11-f581-4685-9e57-a0bf6306c62d
-- title:
--   Honda: ht Small To pow
-- statement:
--   The Honda construction uses the ht Small To pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicationSeriesUnitCoeffNormLe.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicationSeriesUnitCoeffNormLe.lean#L63-L66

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

theorem GlobalTheory.Honda.htSmallTo_pow {f : K⟦X⟧} (hf : HtSmallTo 0 f) (d : ℕ) : HtSmallTo 0 (f ^ d) := by sorry
