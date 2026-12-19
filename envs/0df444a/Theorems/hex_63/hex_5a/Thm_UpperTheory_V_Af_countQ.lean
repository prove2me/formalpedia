-- Prove2me | Theorems.hex_63.hex_5a.Thm_UpperTheory_V_Af_countQ
-- name    : UpperTheory.V.Af.countQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T18:50:05.139382+00:00
-- url     : https://prove2.me/theorems/635a51ff-632d-5169-bade-ad91dc226869
-- title:
--   Af: count Q
-- statement:
--   The Af construction uses the count Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/CountQ.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/CountQ.lean#L9-L10

import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_43.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatR
import Definitions.hex_7b.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_QbarInst
import Definitions.hex_f2.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_LevelQ
import Definitions.hex_5e.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_IsoOfFrob
import Definitions.hex_da.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CountQuadraticOfHyp
import Definitions.hex_0c.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_CountQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.V.Af.countQ :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Af.CountQ := by sorry
