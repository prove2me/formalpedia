-- Prove2me | Theorems.hex_7d.hex_c6.Thm_GlobalTheory_exists_int_sub_eq_mul_of_integral_over
-- name    : GlobalTheory.exists_int_sub_eq_mul_of_integral_over
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:05:13.565421+00:00
-- url     : https://prove2.me/theorems/7dc6ccf7-9b44-45e2-a1d1-2f41b54fbd96
-- title:
--   Global Theory: exists int sub eq mul of integral over
-- statement:
--   The Global Theory construction uses the exists int sub eq mul of integral over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameAdmissibleOfCongrUnitriangular.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameAdmissibleOfCongrUnitriangular.lean#L8-L36

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_30.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdmissibleOfCongrUnitriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.exists_int_sub_eq_mul_of_integral_over {E : Type} [Field E] [NumberField E]
    (g : ℕ) (hg : g ≠ 0) (m : E)
    (hm : ∀ P : HeightOneSpectrum (𝓞 E), (g : 𝓞 E) ∈ P.asIdeal →
      ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ ∃ o : 𝓞 E, (s : E) * m = o) :
    ∃ ξ c : 𝓞 E, m - (ξ : E) = (g : E) * (c : E) * m := by sorry
