-- Prove2me | Theorems.hex_bf.hex_8b.Thm_LateralTheory_EtaleTrace_Cov_ChartGenOn_of
-- name    : LateralTheory.EtaleTrace.Cov.ChartGenOn_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:51.958306+00:00
-- url     : https://prove2.me/theorems/bf8b6a09-a18f-5400-95ff-d5abac861d3d
-- title:
--   Cov: Chart Gen On of
-- statement:
--   The Cov construction uses the Chart Gen On of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ChartGenOnPfCut.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ChartGenOnPfCut.lean#L39-L41

import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen
import Definitions.hex_20.hex_a8.Def_Development_EtaleCohomology_EtaleTrace_ChartGenOnPfCut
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

theorem LateralTheory.EtaleTrace.Cov.ChartGenOn_of (h1 : ChartGenMem) (h2 : ChartGenVal) : ChartGenOn := by sorry
