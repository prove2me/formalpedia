-- Prove2me | Theorems.hex_82.hex_b9.Thm_Formalism_MainNotions_J_neg_ur_vDG
-- name    : Formalism.MainNotions.J.neg_ur_vDG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:45:50.149049+00:00
-- url     : https://prove2.me/theorems/82b9bb0c-5a0b-595b-afeb-74bbda052be8
-- title:
--   J: neg ur v DG
-- statement:
--   The J construction uses the neg ur v DG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLj.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLj.lean#L67-L70

import Definitions.hex_97.hex_a2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLi
import Definitions.hex_62.hex_b2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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

theorem Formalism.MainNotions.J.neg_ur_vDG (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl) :
    -ur D w (vDG D u w) =
      ((-((D.what₂.places.ramIdx w * padicValNat (D.what₂.places.resChar w) (D.mem u).C.DGam : ℕ) : ℤ) : ℤ) : ℝ) := by sorry
