-- Prove2me | Theorems.hex_ac.hex_e6.Thm_Ad3P_CuspidalityAtInfinity_lie_oneL
-- name    : Ad3P.CuspidalityAtInfinity.lie_oneL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:41:39.884788+00:00
-- url     : https://prove2.me/theorems/ace6bff8-9d00-5c44-8396-5b11d7a35e98
-- title:
--   Cuspidality At Infinity: lie one L
-- statement:
--   The Cuspidality At Infinity construction uses the lie one L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L99-L101

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSSDB
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_8d.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphZero
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiLoc
import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_98.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QdetMemAdjSub
import Definitions.hex_03.hex_4f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FinsumOfIntegral
import Theorems.hex_5c.hex_2f.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_lie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
open Ad3P Ad3P.CuspidalityAtInfinity
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm

theorem Ad3P.CuspidalityAtInfinity.lie_oneL (v : InfinitePlace ℚ) : TR.lie ℚ 3 (TR.oneL ℚ 3) = ∑ i : Fin 3, TR.Eop v i i := by sorry
