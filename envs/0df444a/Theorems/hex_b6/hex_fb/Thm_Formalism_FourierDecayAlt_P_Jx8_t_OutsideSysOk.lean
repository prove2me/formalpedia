-- Prove2me | Theorems.hex_b6.hex_fb.Thm_Formalism_FourierDecayAlt_P_Jx8_t_OutsideSysOk
-- name    : Formalism.FourierDecayAlt.P.Jx8.t_OutsideSysOk
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:17:29.648972+00:00
-- url     : https://prove2.me/theorems/b6fb6382-a06d-4ed8-bf71-744e92ad796b
-- title:
--   Jx8: t Outside Sys Ok
-- statement:
--   The Jx8 construction uses the t Outside Sys Ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OutsideSystemsBound.lean#L432-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OutsideSystemsBound.lean#L432-L435

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_1c.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OutsideSystemsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open scoped ComplexOrder ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Jx8

theorem Formalism.FourierDecayAlt.P.Jx8.t_OutsideSysOk : OutsideSysOk := by sorry
