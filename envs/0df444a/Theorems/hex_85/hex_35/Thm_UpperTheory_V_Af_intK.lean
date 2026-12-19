-- Prove2me | Theorems.hex_85.hex_35.Thm_UpperTheory_V_Af_intK
-- name    : UpperTheory.V.Af.intK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:08:23.096944+00:00
-- url     : https://prove2.me/theorems/8535cc3c-ffdb-5158-81d1-e142be8f45f9
-- title:
--   Af: int K
-- statement:
--   The Af construction uses the int K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/IntK.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/IntK.lean#L9-L34

import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Slopes
import Definitions.hex_b7.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_LocCompC
import Definitions.hex_0c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatLoc
import Definitions.hex_2e.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_IntK
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_intK
import Theorems.hex_62.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_intK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.GalOfCusp

theorem UpperTheory.V.Af.intK :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Af.IntK := by sorry
