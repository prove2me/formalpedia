-- Prove2me | Theorems.hex_93.hex_60.Thm_LateralTheory_EtaleTrace_Cov_GenOutChart_of_cut
-- name    : LateralTheory.EtaleTrace.Cov.GenOutChart_of_cut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:12.469848+00:00
-- url     : https://prove2.me/theorems/936080c2-f46d-5787-97e4-1dee384d865a
-- title:
--   Cov: Gen Out Chart of cut
-- statement:
--   The Cov construction uses the Gen Out Chart of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPf.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPf.lean#L16-L25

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

theorem LateralTheory.EtaleTrace.Cov.GenOutChart_of_cut (h1 : LocOpen) (h2 : ChartMap) : GenOutChart := by sorry
