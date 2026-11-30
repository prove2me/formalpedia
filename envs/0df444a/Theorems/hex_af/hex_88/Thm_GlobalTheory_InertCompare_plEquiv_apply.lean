-- Prove2me | Theorems.hex_af.hex_88.Thm_GlobalTheory_InertCompare_plEquiv_apply
-- name    : GlobalTheory.InertCompare.plEquiv_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:42:40.747123+00:00
-- url     : https://prove2.me/theorems/af88eaac-ecd7-5ce8-a687-1df7fc5f3d46
-- title:
--   Inert Compare: pl Equiv apply
-- statement:
--   The Inert Compare construction uses the pl Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TauPlBijective.lean#L68-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TauPlBijective.lean#L68-L68

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ShapeDegreeParity
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TeichmullerFactorisation
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open GlobalTheory GlobalTheory.InertCompare

theorem GlobalTheory.InertCompare.plEquiv_apply (D : D7) (z : Bool × HH D) : plEquiv D z = tauPl D z := by sorry
