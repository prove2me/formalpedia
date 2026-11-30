-- Prove2me | Theorems.hex_59.hex_99.Thm_GlobalTheory_T_topSize_add_le_three_halves_scale
-- name    : GlobalTheory.T.topSize_add_le_three_halves_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:51:04.805685+00:00
-- url     : https://prove2.me/theorems/59992089-a19e-5469-92c8-ca1525b42638
-- title:
--   T: top Size add le three halves scale
-- statement:
--   The T construction uses the top Size add le three halves scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopSizeAddLeThreeHalvesScaleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopSizeAddLeThreeHalvesScaleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_11.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopSizeAddLeThreeHalvesScale
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_18.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopSizeAddLeThreeHalvesScaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.topSize_add_le_three_halves_scale : ∀ (D : D7) (L : SizeData₂ D) (_ : ParameterChoice' D L), 4 ≤ L.sc.x → ∀ t, (L.bT t : ℝ) + L.sc.b' / L.sc.x ≤ 3 / 2 * L.sc.b' := by sorry
