-- Prove2me | Theorems.hex_86.hex_04.Thm_UpperTheory_V_Sd_eisCoef
-- name    : UpperTheory.V.Sd.eisCoef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:29.441322+00:00
-- url     : https://prove2.me/theorems/86047da0-7dbc-431a-8a23-ea226be263b0
-- title:
--   Sd: eis Coef
-- statement:
--   The Sd construction uses the eis Coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/EisCoef.lean#L158-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/EisCoef.lean#L158-L168

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_cc.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_TsumNormEisensteinTranslate
import Definitions.hex_97.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_Lipschitz
import Definitions.hex_ee.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisCoef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex UpperHalfPlane UpperTheory.V.Af

theorem UpperTheory.V.Sd.eisCoef :
    UpperTheory.V.Sd.EisCoef := by sorry
