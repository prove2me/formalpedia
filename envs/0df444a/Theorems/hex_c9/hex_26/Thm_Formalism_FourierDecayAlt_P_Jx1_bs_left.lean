-- Prove2me | Theorems.hex_c9.hex_26.Thm_Formalism_FourierDecayAlt_P_Jx1_bs_left
-- name    : Formalism.FourierDecayAlt.P.Jx1.bs_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:15:04.287098+00:00
-- url     : https://prove2.me/theorems/c9265f71-500e-4431-9544-14606c74aad2
-- title:
--   Jx1: bs left
-- statement:
--   The Jx1 construction uses the bs left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PsdFormConjRewrite.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PsdFormConjRewrite.lean#L128-L133

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_e2.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsdFormConjRewrite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open scoped ComplexOrder ComplexConjugate nonZeroDivisors
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Jx1
variable {E : Type} [Field E]

theorem Formalism.FourierDecayAlt.P.Jx1.bs_left (h : TB.Pt E) (s : ℕ) (t : E) (k : ℕ) (hk : k < h.length) :
    TB.blockStart (h ++ [(s, t)]) k = TB.blockStart h k := by sorry
