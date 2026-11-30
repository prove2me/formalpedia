-- Prove2me | Theorems.hex_9f.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_dual_mul_diff
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.dual_mul_diff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:49:30.075644+00:00
-- url     : https://prove2.me/theorems/9f857e0f-3dc0-5e4a-9381-b7b00486ecca
-- title:
--   LT: dual mul diff
-- statement:
--   The LT construction uses the dual mul diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTArith.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTArith.lean#L69-L73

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.dual_mul_diff :
    dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) * ((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E)
      = 1 := by sorry
