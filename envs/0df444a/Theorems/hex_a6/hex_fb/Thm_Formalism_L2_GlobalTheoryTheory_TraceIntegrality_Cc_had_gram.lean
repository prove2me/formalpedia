-- Prove2me | Theorems.hex_a6.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_had_gram
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.had_gram
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:10.52732+00:00
-- url     : https://prove2.me/theorems/a6fbe14c-c871-589c-adc2-15018bd597a9
-- title:
--   Cc: had gram
-- statement:
--   The Cc construction uses the had gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L58-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L58-L74

import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
open Formalism.BasicNotions

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.had_gram (S : HSpace E) (hF : GramFac S) (φ : E →+* ℂ) {k : ℕ} (x : Fin k → S.V)
    (M : Matrix (Fin k) (Fin k) E) (hM : ∀ i j, M i j = S.hT (x i) (x j)) :
    ‖φ M.det‖ ≤ ∏ c, ‖φ (S.hT (x c) (x c))‖ := by sorry
