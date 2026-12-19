-- Prove2me | Theorems.hex_6e.hex_de.Thm_UpperTheory_V_Af_numberU3_of_admissible
-- name    : UpperTheory.V.Af.numberU3_of_admissible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T19:07:50.807482+00:00
-- url     : https://prove2.me/theorems/6edea99d-85ba-5ced-bd2a-e060daf236f4
-- title:
--   Af: number U3 of admissible
-- statement:
--   The Af construction uses the number U3 of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/CongruenceNumberRankThree.lean#L14-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/CongruenceNumberRankThree.lean#L14-L63

import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_f0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Classifies
import Definitions.hex_56.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_CountK
import Definitions.hex_0c.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_CountQ
import Definitions.hex_f3.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_NewformAut
import Definitions.hex_e6.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusTraceCountBoundOfCmEigensystemCount
import Definitions.hex_53.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusTraceCountBoundOfRatEigensystemCount
import Definitions.hex_af.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsNormVEqPrimePowLeFinrank
import Definitions.hex_c9.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusTraceNormNonzeroLogBound
import Definitions.hex_90.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_CongruenceNumberRankThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af

theorem UpperTheory.V.Af.numberU3_of_admissible :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Af.CongruenceNumberRankThree := by sorry
