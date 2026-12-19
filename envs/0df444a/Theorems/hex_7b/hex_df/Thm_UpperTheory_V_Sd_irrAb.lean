-- Prove2me | Theorems.hex_7b.hex_df.Thm_UpperTheory_V_Sd_irrAb
-- name    : UpperTheory.V.Sd.irrAb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:30:17.825693+00:00
-- url     : https://prove2.me/theorems/7bdf789a-5fce-5724-bea2-c976115ba3d6
-- title:
--   Sd: irr Ab
-- statement:
--   The Sd construction uses the irr Ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/IrrAb.lean#L6-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/IrrAb.lean#L6-L78

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_27.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Clifford
import Definitions.hex_43.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_IrrAb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.N UpperTheory.V.Af UpperTheory.V.U3

theorem UpperTheory.V.Sd.irrAb :
    UpperTheory.V.Sd.IrrAb := by sorry
