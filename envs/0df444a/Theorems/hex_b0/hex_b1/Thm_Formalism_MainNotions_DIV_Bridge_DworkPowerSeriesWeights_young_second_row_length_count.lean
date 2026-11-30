-- Prove2me | Theorems.hex_b0.hex_b1.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_young_second_row_length_count
-- name    : Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.young_second_row_length_count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:54:54.860403+00:00
-- url     : https://prove2.me/theorems/b0b1477a-dec5-4fc7-a52f-cba857d5e6b4
-- title:
--   Dwork Power Series Weights: young second row length count
-- statement:
--   The Dwork Power Series Weights construction uses the young second row length count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/DworkPowerSeriesWeights.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/DworkPowerSeriesWeights.lean#L21-L36

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds

theorem Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.young_second_row_length_count (μ : YoungDiagram) :
    (Finset.univ.filter (fun c : Fin (μ.rowLen 0) => 2 ≤ μ.colLen c)).card = μ.rowLen 1 := by sorry
