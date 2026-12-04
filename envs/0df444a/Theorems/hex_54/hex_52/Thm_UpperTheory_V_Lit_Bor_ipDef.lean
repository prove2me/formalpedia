-- Prove2me | Theorems.hex_54.hex_52.Thm_UpperTheory_V_Lit_Bor_ipDef
-- name    : UpperTheory.V.Lit.Bor.ipDef
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:13:28.71156+00:00
-- url     : https://prove2.me/theorems/5452e070-3fc5-5e66-8b93-88ddf878d58d
-- title:
--   Bor: ip Def
-- statement:
--   The Bor construction uses the ip Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/BorelHarmonicForms/IpDef.lean#L5-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/BorelHarmonicForms/IpDef.lean#L5-L27

import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Definitions.hex_02.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_IpDef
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

theorem UpperTheory.V.Lit.Bor.ipDef :
    UpperTheory.V.Lit.Bor.IpDef := by sorry
