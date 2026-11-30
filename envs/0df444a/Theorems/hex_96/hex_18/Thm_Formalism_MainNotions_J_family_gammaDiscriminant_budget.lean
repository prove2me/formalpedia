-- Prove2me | Theorems.hex_96.hex_18.Thm_Formalism_MainNotions_J_family_gammaDiscriminant_budget
-- name    : Formalism.MainNotions.J.family_gammaDiscriminant_budget
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:19.235939+00:00
-- url     : https://prove2.me/theorems/96187e30-4cfb-5374-89d2-209950fd62cf
-- title:
--   J: family gamma Discriminant budget
-- statement:
--   The J construction uses the family gamma Discriminant budget property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLbud.lean#L125-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLbud.lean#L125-L132

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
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
open Formalism.BasicNotions
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.family_gammaDiscriminant_budget {eps : ℝ} (Fm : FamP eps) (hT : TuSize Fm) (hDl : DlSize Fm) (hG : DGamSize Fm) :
    ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, WeightDegreeSizes.StabiliserLogBound (Fm.D x i) (Fm.L x i) C := by sorry
