-- Prove2me | Theorems.hex_c8.hex_62.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_wincl_mono
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.wincl_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:12.78535+00:00
-- url     : https://prove2.me/theorems/c8621b3f-51dd-5760-8323-30822693fbfc
-- title:
--   Chart: wincl mono
-- statement:
--   The Chart construction uses the wincl mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWCovPf.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWCovPf.lean#L8-L19

import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
import Definitions.hex_f4.hex_97.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.wincl_mono (d : ℕ) : Mono (Wincl d) := by sorry
