-- Prove2me | Theorems.hex_c8.hex_c5.Thm_LateralTheory_EtaleTrace_Cov_ChartGenOn_of_val
-- name    : LateralTheory.EtaleTrace.Cov.ChartGenOn_of_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:50.233592+00:00
-- url     : https://prove2.me/theorems/c8c5482e-e40a-54a3-9f78-a80195158e45
-- title:
--   Cov: Chart Gen On of val
-- statement:
--   The Cov construction uses the Chart Gen On of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ChartGenOnPf.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ChartGenOnPf.lean#L8-L8

import Definitions.hex_20.hex_a8.Def_Development_EtaleCohomology_EtaleTrace_ChartGenOnPfCut
import Definitions.hex_de.hex_0d.Def_Development_EtaleCohomology_EtaleTrace_ChartGenOnPf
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
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.ChartGenOn_of_val (h : ChartGenVal) : ChartGenOn := by sorry
