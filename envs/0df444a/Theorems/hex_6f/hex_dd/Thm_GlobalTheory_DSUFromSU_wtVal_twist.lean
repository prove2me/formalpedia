-- Prove2me | Theorems.hex_6f.hex_dd.Thm_GlobalTheory_DSUFromSU_wtVal_twist
-- name    : GlobalTheory.DSUFromSU.wtVal_twist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:31.128783+00:00
-- url     : https://prove2.me/theorems/6fdd4a96-80b9-528a-af0c-00f0b3dfe48f
-- title:
--   DSUFrom SU: wt Val twist
-- statement:
--   The DSUFrom SU construction uses the wt Val twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesCharacterOfParameter.lean#L123-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesCharacterOfParameter.lean#L123-L138

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsGlobalCharDetPow
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermute
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescent
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
import Definitions.hex_e9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesCharacterOfParameter
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ef.hex_d5.Thm_GlobalTheory_DSSU_exists_isHaarMeasure_SUJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.HCChar GlobalTheory.SUChar GlobalTheory.Published
open GlobalTheory.Orb (ujMat ujRep IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset IsParS IsParU IsHCS IsHCU Ext exists_isHaarMeasure_SUJ)
open GlobalTheory.DSId (IsHCDS)
open GlobalTheory.SqIntSU (scalarMul unitScalar)
open GlobalTheory GlobalTheory.DSUFromSU
variable {n : ℕ}

theorem GlobalTheory.DSUFromSU.wtVal_twist (hn : n ≠ 0) (lam θ : Fin n → ℝ) (m : ℤ) (hm : ∑ a, lam a = m) (w : Equiv.Perm (Fin n)) :
    wtVal (lam ∘ w.symm) θ = (Circle.exp ((∑ a, θ a) / n) : ℂ) ^ m *
      wtVal ((fun a => lam a - (m : ℝ) / n) ∘ w.symm) (fun a => θ a - (∑ b, θ b) / n) := by sorry
