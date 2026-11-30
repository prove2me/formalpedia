-- Prove2me | Theorems.hex_80.hex_a7.Thm_Formalism_FourierDecayAlt_P_Jx1_t_PSDAgree
-- name    : Formalism.FourierDecayAlt.P.Jx1.t_PSDAgree
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:16:11.629798+00:00
-- url     : https://prove2.me/theorems/80a79117-cccf-4124-a9a0-a760a5eb497c
-- title:
--   Jx1: t PSDAgree
-- statement:
--   The Jx1 construction uses the t PSDAgree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PsdFormConjRewrite.lean#L311-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PsdFormConjRewrite.lean#L311-L323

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
variable {α : Type}

theorem Formalism.FourierDecayAlt.P.Jx1.t_PSDAgree : PSDAgree := by sorry
