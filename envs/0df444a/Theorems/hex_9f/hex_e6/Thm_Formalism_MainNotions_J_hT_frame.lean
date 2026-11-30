-- Prove2me | Theorems.hex_9f.hex_e6.Thm_Formalism_MainNotions_J_hT_frame
-- name    : Formalism.MainNotions.J.hT_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:09:37.6907+00:00
-- url     : https://prove2.me/theorems/9fe63cd9-6070-5634-8869-16ce520bca91
-- title:
--   J: h T frame
-- statement:
--   The J construction uses the h T frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLw.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLw.lean#L13-L20

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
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
open Formalism.BasicNotions NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.J.hT_frame {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (x : S.V) :
    S.hT x x = ∑ i, ∑ j, star (S.frame.repr x i) * S.gram i j * S.frame.repr x j := by sorry
