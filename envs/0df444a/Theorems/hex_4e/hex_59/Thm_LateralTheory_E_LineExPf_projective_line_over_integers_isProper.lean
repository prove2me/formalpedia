-- Prove2me | Theorems.hex_4e.hex_59.Thm_LateralTheory_E_LineExPf_projective_line_over_integers_isProper
-- name    : LateralTheory.E.LineExPf.projective_line_over_integers_isProper
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:00:14.218386+00:00
-- url     : https://prove2.me/theorems/4e59c28e-59e5-5222-826e-ced9a524d9a8
-- title:
--   Line Ex Pf: projective line over integers is Proper
-- statement:
--   The Line Ex Pf construction uses the projective line over integers is Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineExPf.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineExPf.lean#L31-L44

import Definitions.hex_a3.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_ChowLCut
import Definitions.hex_1e.hex_d1.Def_Development_EtaleCohomology_EtaleSheaves_LineExPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.LineExPf
attribute [local instance] MvPolynomial.gradedAlgebra

theorem LateralTheory.E.LineExPf.projective_line_over_integers_isProper : IsProper (terminal.from P1) := by sorry
