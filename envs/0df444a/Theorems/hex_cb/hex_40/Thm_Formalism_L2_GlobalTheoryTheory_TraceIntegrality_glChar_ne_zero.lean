-- Prove2me | Theorems.hex_cb.hex_40.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_glChar_ne_zero
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:09:02.552499+00:00
-- url     : https://prove2.me/theorems/cb40a30d-f748-5d61-885a-5571bc66972e
-- title:
--   Trace Integrality: gl Char ne zero
-- statement:
--   The Trace Integrality construction uses the gl Char ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L17-L21

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] [CharZero K] {n : ℕ} (χ : GL (Fin n) K →* K)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_ne_zero (g : GL (Fin n) K) : χ g ≠ 0 := by sorry
