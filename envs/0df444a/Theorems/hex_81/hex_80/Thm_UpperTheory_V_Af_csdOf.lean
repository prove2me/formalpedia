-- Prove2me | Theorems.hex_81.hex_80.Thm_UpperTheory_V_Af_csdOf
-- name    : UpperTheory.V.Af.csdOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:02:22.690515+00:00
-- url     : https://prove2.me/theorems/8180a686-e013-5a02-838a-d41f3856ae9c
-- title:
--   Af: csd Of
-- statement:
--   The Af construction uses the csd Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/CsdOf.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/CsdOf.lean#L7-L32

import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_b2.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_AutBridge
import Definitions.hex_12.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SelfDualC
import Definitions.hex_02.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_CsdOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp GlobalTheory.HeckeGal

theorem UpperTheory.V.Af.csdOf :
    UpperTheory.V.Af.HypothesesH → UpperTheory.V.Af.CsdOf := by sorry
