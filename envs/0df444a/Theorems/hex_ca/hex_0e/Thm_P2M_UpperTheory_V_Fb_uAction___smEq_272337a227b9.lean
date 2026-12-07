-- Prove2me | Theorems.hex_ca.hex_0e.Thm_P2M_UpperTheory_V_Fb_uAction___smEq_272337a227b9
-- name    : P2M_UpperTheory_V_Fb_uAction___smEq_272337a227b9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:56:42.635086+00:00
-- url     : https://prove2.me/theorems/ca0e63db-c562-5997-bb51-b2b1b8cfee70
-- title:
--   P2 M Upper Theory V Fb u Action   sm Eq 272337a227b9: P2 M Upper Theory V Fb u Action   sm Eq 272337a227b9
-- statement:
--   The P2 M Upper Theory V Fb u Action   sm Eq 272337a227b9 construction uses the P2 M Upper Theory V Fb u Action   sm Eq 272337a227b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/CoeSmEqSymm.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/CoeSmEqSymm.lean#L50-L52

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
import Definitions.hex_ce.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ContDiffChartOfIsArchSmooth
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}

theorem P2M_UpperTheory_V_Fb_uAction___smEq_272337a227b9 (X : TR.Lie E a) (φ : TR.Sm E a) :
    uAction (UniversalEnvelopingAlgebra.ι ℝ (lieEq E a X)) (smEq E a φ) = smEq E a (TR.lie E a X φ) := by sorry

alias «UpperTheory».«V».«Fb».«uAction_ι_smEq» := P2M_UpperTheory_V_Fb_uAction___smEq_272337a227b9
