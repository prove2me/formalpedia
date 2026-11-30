-- Prove2me | Theorems.hex_8f.hex_aa.Thm_Formalism_MainNotions_J_valGe_iff
-- name    : Formalism.MainNotions.J.valGe_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:45:53.674048+00:00
-- url     : https://prove2.me/theorems/8faa45f4-b96b-57d3-a987-ec3b7bdc7107
-- title:
--   J: val Ge iff
-- statement:
--   The J construction uses the val Ge iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLj.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLj.lean#L33-L40

import Definitions.hex_97.hex_a2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLi
import Definitions.hex_62.hex_b2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLj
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.valGe_iff (D : D7) (w : D.what₂.places.Pl) (y : D.what₂.LL) (k : ℤ) :
    ((k : ℤ) : WithTop ℤ) ≤ D.what₂.places.val w y ↔ (y = 0 ∨ (k : ℝ) ≤ (vAdd (D.plEq w) y : ℝ)) := by sorry
