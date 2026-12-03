-- Prove2me | Theorems.hex_b1.hex_b2.Thm_Formalism_MainNotions_J_family_level_column_bound
-- name    : Formalism.MainNotions.J.family_level_column_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:22.393651+00:00
-- url     : https://prove2.me/theorems/b1b29b31-04ef-54aa-8a4d-955c2840d136
-- title:
--   J: family level column bound
-- statement:
--   The J construction uses the family level column bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLs.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLs.lean#L35-L43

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

theorem Formalism.MainNotions.J.family_level_column_bound {eps : ℝ} (Fm : FamP eps)
    (hE : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      (∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp (Fm.D x i) u) ∧ (∀ u, Formalism.MainNotions.product_first_zeroth_parts.TupleChainSharpColumnValuation (Fm.X x i) (Fm.ex x hx i).tw u) ∧
        LevelPrimeCoprimeStabiliser (Fm.D x i) ∧ ServedHasModel (Fm.Gx x i) Fm.GK) : FamilyLevelPrimeInputs Fm := by sorry
