-- Prove2me | Theorems.hex_b3.hex_cb.Thm_P2M_GlobalTheory_ArcQ_Isolate_cc_sub__4b2a6b28a353
-- name    : P2M_GlobalTheory_ArcQ_Isolate_cc_sub__4b2a6b28a353
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:11.423851+00:00
-- url     : https://prove2.me/theorems/b3cb7a39-dab4-5267-907a-e2e5a4434179
-- title:
--   P2 M Global Theory Arc Q Isolate cc sub  4b2a6b28a353: P2 M Global Theory Arc Q Isolate cc sub  4b2a6b28a353
-- statement:
--   The P2 M Global Theory Arc Q Isolate cc sub  4b2a6b28a353 construction uses the P2 M Global Theory Arc Q Isolate cc sub  4b2a6b28a353 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IntEqOfWeightedSumEqWithSmallErrors.lean#L151-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IntEqOfWeightedSumEqWithSmallErrors.lean#L151-L151

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaPf
import Definitions.hex_bc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntEqOfWeightedSumEqWithSmallErrors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.Isolate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_ArcQ_Isolate_cc_sub__4b2a6b28a353 (x y : E) : cc (x - y) = cc x - cc y := by sorry

alias «GlobalTheory».«ArcQ».«Isolate».«cc_sub'» := P2M_GlobalTheory_ArcQ_Isolate_cc_sub__4b2a6b28a353
