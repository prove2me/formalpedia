-- Prove2me | Theorems.hex_a7.hex_55.Thm_GlobalTheory_DSUFromSU_Small_rank_one
-- name    : GlobalTheory.DSUFromSU.Small.rank_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:18:38.279096+00:00
-- url     : https://prove2.me/theorems/a755a0fa-3ba1-5f32-88e3-df3969b797cb
-- title:
--   Small: rank one
-- statement:
--   The Small construction uses the rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesCharacterOfParameter.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesCharacterOfParameter.lean#L71-L80

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsGlobalCharDetPow
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermute
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescent
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
import Definitions.hex_e9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesCharacterOfParameter
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_FormalDegree_Model_rank_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DSUFromSU GlobalTheory.DSUFromSU.Small
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.HCChar GlobalTheory.FormalDegree.Model
open GlobalTheory.Dec (IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep IsCharFn IsRegSS)

theorem GlobalTheory.DSUFromSU.Small.rank_one (ε : Fin 1 → Bool) (μ : Measure (UJ ε)) [μ.IsHaarMeasure] (lam : Fin 1 → ℝ)
    (h : Formalism.QuantumDeterminants.IsHCParam lam) : Concl ε μ lam := by sorry
