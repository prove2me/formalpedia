-- Prove2me | Theorems.hex_d6.hex_7d.Thm_GlobalTheory_SWQ_HeisenbergBilinear_half_mul_two_AF
-- name    : GlobalTheory.SWQ.HeisenbergBilinear.half_mul_two_AF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:44:58.873179+00:00
-- url     : https://prove2.me/theorems/d67d7093-dac5-5381-ad6d-4c1206c08c75
-- title:
--   Heisenberg Bilinear: half mul two AF
-- statement:
--   The Heisenberg Bilinear construction uses the half mul two AF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean#L58-L59

import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfMulTwoAF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable [NumberField F]

theorem GlobalTheory.SWQ.HeisenbergBilinear.half_mul_two_AF : algebraMap F (AF F) (1 / 2) * 2 = 1 := by sorry
