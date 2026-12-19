-- Prove2me | Theorems.hex_c7.hex_8b.Thm_UpperTheory_V_Lit_Bor_harmEx
-- name    : UpperTheory.V.Lit.Bor.harmEx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:00:15.819425+00:00
-- url     : https://prove2.me/theorems/c78b8f9c-45d3-5a9a-ac46-a961ed7d96d6
-- title:
--   Bor: harm Ex
-- statement:
--   The Bor construction uses the harm Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/BorelHarmonicForms/HarmEx.lean#L10-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/BorelHarmonicForms/HarmEx.lean#L10-L48

import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Definitions.hex_79.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_LevelCo
import Definitions.hex_6d.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_PiHarm
import Definitions.hex_8b.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_OneEig
import Definitions.hex_40.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_CuspSq
import Definitions.hex_60.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_InclFacts
import Definitions.hex_0d.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_HarmEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible UpperTheory.V.Lit UpperTheory.V.Lit.Bor
open scoped TensorProduct

theorem UpperTheory.V.Lit.Bor.harmEx :
    UpperTheory.V.Lit.Bor.HarmEx := by sorry
