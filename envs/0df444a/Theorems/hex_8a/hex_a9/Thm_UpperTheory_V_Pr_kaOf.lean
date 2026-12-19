-- Prove2me | Theorems.hex_8a.hex_a9.Thm_UpperTheory_V_Pr_kaOf
-- name    : UpperTheory.V.Pr.kaOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:20:17.982102+00:00
-- url     : https://prove2.me/theorems/8aa98a8d-8462-50a0-af31-915a2288a47c
-- title:
--   Pr: ka Of
-- statement:
--   The Pr construction uses the ka Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ValIntLe.lean#L102-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ValIntLe.lean#L102-L139

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_2b.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_UnramIff
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IneAbs
import Definitions.hex_d4.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ValIntLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Base UpperTheory.V.Pr

theorem UpperTheory.V.Pr.kaOf :
    UpperTheory.V.Sd.AlgCyc → UpperTheory.V.Sd.AlgRes → UpperTheory.V.Pr.KaOf := by sorry
