-- Prove2me | Theorems.hex_7e.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_hT_smul_left
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.hT_smul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:50:14.431697+00:00
-- url     : https://prove2.me/theorems/7ee0722e-0ada-5b79-94d4-877de47cb51e
-- title:
--   LT: h T smul left
-- statement:
--   The LT construction uses the h T smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTArith.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTArith.lean#L43-L45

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.hT_smul_left (S : HSpace E) (c : E) (x y : S.V) : S.hT (c • x) y = star c * S.hT x y := by sorry
