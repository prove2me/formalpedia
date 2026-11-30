-- Prove2me | Theorems.hex_c1.hex_bb.Thm_Formalism_FourierDecayAlt_P_S6x4_trace_conj
-- name    : Formalism.FourierDecayAlt.P.S6x4.trace_conj
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:20:48.290054+00:00
-- url     : https://prove2.me/theorems/c1bb873e-013d-4bb4-b7f9-620054dff355
-- title:
--   S6x4: trace conj
-- statement:
--   The S6x4 construction uses the trace conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SplitPrimeToDifferent.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SplitPrimeToDifferent.lean#L31-L33

import Definitions.hex_c7.hex_e4.Def_Formalism_HermitianCurvature_PrimeToDifferent
import Definitions.hex_ca.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SplitPrimeToDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S6x4
open Formalism.FourierDecayAlt.S6
open NumberField NumberField.IsCMField Module
open scoped nonZeroDivisors

theorem Formalism.FourierDecayAlt.P.S6x4.trace_conj (E : Type) [Field E] [NumberField E] [IsCMField E] (x : E) :
    Algebra.trace ℚ E (complexConj E x) = Algebra.trace ℚ E x := by sorry
