-- Prove2me | Theorems.hex_ae.hex_71.Thm_Formalism_MainNotions_J_aniso_of_definite
-- name    : Formalism.MainNotions.J.aniso_of_definite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:09:46.287584+00:00
-- url     : https://prove2.me/theorems/ae71e4ac-f669-5435-b42f-dc246a548be4
-- title:
--   J: aniso of definite
-- statement:
--   The J construction uses the aniso of definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLw.lean#L22-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLw.lean#L22-L93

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

theorem Formalism.MainNotions.J.aniso_of_definite {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (τ : E →+* ℂ)
    (hτ : ∀ a, τ (star a) = starRingEnd ℂ (τ a)) (h1 : S.SigOK) (h2 : S.IsDefinite) (x : S.V) (hx : x ≠ 0) :
    S.hT x x ≠ 0 := by sorry
