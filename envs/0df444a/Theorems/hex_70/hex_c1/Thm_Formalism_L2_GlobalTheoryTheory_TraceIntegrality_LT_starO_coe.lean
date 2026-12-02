-- Prove2me | Theorems.hex_70.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_starO_coe
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.starO_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:13.639728+00:00
-- url     : https://prove2.me/theorems/70c10492-603c-560c-9dfc-91de402770e1
-- title:
--   LT: star O coe
-- statement:
--   The LT construction uses the star O coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTArith.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTArith.lean#L17-L17

import Mathlib
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_d4.hex_17.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField FractionalIdeal
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.starO_coe (w : 𝓞 E) : ((starO w : 𝓞 E) : E) = star (w : E) := by sorry
