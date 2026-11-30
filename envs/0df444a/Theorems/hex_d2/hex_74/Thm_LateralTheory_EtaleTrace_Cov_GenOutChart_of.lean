-- Prove2me | Theorems.hex_d2.hex_74.Thm_LateralTheory_EtaleTrace_Cov_GenOutChart_of
-- name    : LateralTheory.EtaleTrace.Cov.GenOutChart_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:09.085949+00:00
-- url     : https://prove2.me/theorems/d274538f-ba33-5af3-93de-7911e08bd807
-- title:
--   Cov: Gen Out Chart of
-- statement:
--   The Cov construction uses the Gen Out Chart of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPf.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPf.lean#L63-L64

import Definitions.hex_19.hex_06.Def_Development_EtaleCohomology_EtaleTrace_GenOutPf
import Definitions.hex_6c.hex_dd.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPf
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
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.GenOutChart_of (h1 : ChartRing) (h2 : ChartGen) : GenOutChart := by sorry
