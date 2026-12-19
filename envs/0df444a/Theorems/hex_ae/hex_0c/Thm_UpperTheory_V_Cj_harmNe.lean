-- Prove2me | Theorems.hex_ae.hex_0c.Thm_UpperTheory_V_Cj_harmNe
-- name    : UpperTheory.V.Cj.harmNe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:22:34.916184+00:00
-- url     : https://prove2.me/theorems/ae0cb165-5621-5ea8-934e-cc8d5934896f
-- title:
--   Cj: harm Ne
-- statement:
--   The Cj construction uses the harm Ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/CobordismLinearRelations/HarmNe.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/CobordismLinearRelations/HarmNe.lean#L9-L30

import Definitions.hex_e1.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_ClozelConjCOfSteps
import Definitions.hex_0d.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_HarmEx
import Definitions.hex_94.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_HarmLin
import Definitions.hex_a0.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_FinExC
import Definitions.hex_74.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_HarmNe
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
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.LFun
open UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor UpperTheory.V.Cj
open scoped TensorProduct

theorem UpperTheory.V.Cj.harmNe :
    UpperTheory.V.Cj.HarmNe := by sorry
