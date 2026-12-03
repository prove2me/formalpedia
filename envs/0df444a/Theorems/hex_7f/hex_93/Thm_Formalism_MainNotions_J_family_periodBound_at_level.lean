-- Prove2me | Theorems.hex_7f.hex_93.Thm_Formalism_MainNotions_J_family_periodBound_at_level
-- name    : Formalism.MainNotions.J.family_periodBound_at_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:03:17.413137+00:00
-- url     : https://prove2.me/theorems/7f93a9fc-b990-5426-a000-cf8b11d89a4d
-- title:
--   J: family period Bound at level
-- statement:
--   The J construction uses the family period Bound at level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLs.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLs.lean#L55-L69

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_1f.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.family_periodBound_at_level {eps : ℝ} (Fm : FamP eps) (hS : ServF Fm)
    (hE : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      ((∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp (Fm.D x i) u) ∧ (∀ u, Formalism.MainNotions.product_first_zeroth_parts.TupleChainSharpColumnValuation (Fm.X x i) (Fm.ex x hx i).tw u) ∧
        (∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 (Fm.D x i) u)) ∧
      (TwistedChainIntegral (Fm.D x i) (Fm.ex x hx i).tw ∧ PeriodClassSumWeyl (Fm.D x i) ∧
        TwistedPeriodIntegral (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw) ∧
      LevelPrimeCoprimeStabiliser (Fm.D x i) ∧ ServedHasModel (Fm.Gx x i) Fm.GK) {C1 C2 : ℝ} (hCL : FamilyPeriodFormCond Fm C1 C2) (hSg : familySizeBoundAtTypePrime Fm C1)
    (hlin : ∀ x (i : Fm.Ix x), PerColSmul (Fm.D x i)) : familyL2Bound Fm ∧ familyFourthComplement Fm := by sorry
