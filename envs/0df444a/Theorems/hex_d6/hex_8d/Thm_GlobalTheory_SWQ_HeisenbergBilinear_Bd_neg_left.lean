-- Prove2me | Theorems.hex_d6.hex_8d.Thm_GlobalTheory_SWQ_HeisenbergBilinear_Bd_neg_left
-- name    : GlobalTheory.SWQ.HeisenbergBilinear.Bd_neg_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:45:09.483353+00:00
-- url     : https://prove2.me/theorems/d68dfaf5-19a0-55b1-868a-3788a44d78e9
-- title:
--   Heisenberg Bilinear: Bd neg left
-- statement:
--   The Heisenberg Bilinear construction uses the Bd neg left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean#L40-L42

import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfMulTwoAF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
variable {F : Type} [Field F] {N : ℕ}
open GlobalTheory.SWQ.HeisenbergBilinear
variable {R : Type} [CommRing R] [Algebra F R] (a : Fin N → F)

theorem GlobalTheory.SWQ.HeisenbergBilinear.Bd_neg_left (u x : Fin N → R) : Bd R a (-u) x = -Bd R a u x := by sorry
