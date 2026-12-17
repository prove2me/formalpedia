-- Prove2me | Theorems.hex_49.hex_52.Thm_MainStatements_Tam_Plug_tamagawa_number_upper_bound
-- name    : MainStatements.Tam.Plug.tamagawa_number_upper_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:03:33.434485+00:00
-- url     : https://prove2.me/theorems/495284e8-6b4d-5f4e-8891-cf68f32a4c1b
-- title:
--   Plug: tamagawa number upper bound
-- statement:
--   The Plug construction uses the tamagawa number upper bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/TamagawaNumberUpperBoundAlt.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/TamagawaNumberUpperBoundAlt.lean#L8-L8

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_a9.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ConstantSupremum_Imports
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ArchimedeanTamagawaUpperBound
import Definitions.hex_50.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberUpperBound
import Definitions.hex_38.hex_08.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberUpperBoundAlt
import Theorems.hex_04.hex_77.Thm_MainStatements_Tam_tamagawa_number_upper_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.Tam MainStatements.Tam.Plug

theorem MainStatements.Tam.Plug.tamagawa_number_upper_bound : _root_.MainStatements.Tam.ArchimedeanTamagawaUpperBound := by sorry
