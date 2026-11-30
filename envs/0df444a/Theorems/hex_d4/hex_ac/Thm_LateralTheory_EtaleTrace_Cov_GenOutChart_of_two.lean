-- Prove2me | Theorems.hex_d4.hex_ac.Thm_LateralTheory_EtaleTrace_Cov_GenOutChart_of_two
-- name    : LateralTheory.EtaleTrace.Cov.GenOutChart_of_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:02.714222+00:00
-- url     : https://prove2.me/theorems/d4acf4aa-59a0-5b49-a562-5c40e2cf27fa
-- title:
--   Cov: Gen Out Chart of two
-- statement:
--   The Cov construction uses the Gen Out Chart of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPfGen.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPfGen.lean#L40-L41

import Definitions.hex_e8.hex_8c.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfSect
import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen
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

theorem LateralTheory.EtaleTrace.Cov.GenOutChart_of_two (h1 : ChartOverK) (h2 : ChartGenOn) : GenOutChart := by sorry
