-- Prove2me | Theorems.hex_5a.hex_13.Thm_LateralTheory_EtaleTrace_Cov_GenInPf_GenAwayEval_of
-- name    : LateralTheory.EtaleTrace.Cov.GenInPf.GenAwayEval_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:40.967646+00:00
-- url     : https://prove2.me/theorems/5a1381c3-8d7f-5767-a18b-22b8b03b0d61
-- title:
--   Gen In Pf: Gen Away Eval of
-- statement:
--   The Gen In Pf construction uses the Gen Away Eval of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenAwayEvalPf.lean#L119-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenAwayEvalPf.lean#L119-L129

import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
import Definitions.hex_62.hex_ca.Def_Development_EtaleCohomology_EtaleTrace_GenAwayEvalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov LateralTheory.EtaleTrace.Cov.GenInPf
variable {k : Type} [Field k] {N : ℕ}

theorem LateralTheory.EtaleTrace.Cov.GenInPf.GenAwayEval_of : GenAwayEval := by sorry
