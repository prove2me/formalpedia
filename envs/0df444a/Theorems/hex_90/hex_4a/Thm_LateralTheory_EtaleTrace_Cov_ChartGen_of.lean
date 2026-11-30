-- Prove2me | Theorems.hex_90.hex_4a.Thm_LateralTheory_EtaleTrace_Cov_ChartGen_of
-- name    : LateralTheory.EtaleTrace.Cov.ChartGen_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:34.276312+00:00
-- url     : https://prove2.me/theorems/904a1427-4c8e-59a3-befd-0572ec245253
-- title:
--   Cov: Chart Gen of
-- statement:
--   The Cov construction uses the Chart Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPfGen.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPfGen.lean#L36-L38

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

theorem LateralTheory.EtaleTrace.Cov.ChartGen_of (h1 : ChartOverK) (h2 : ChartGenOn) : ChartGen := by sorry
