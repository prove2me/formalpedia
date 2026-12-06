-- Prove2me | Theorems.hex_da.hex_5c.Thm_P2M_UpperTheory_V_Fb_uTR___e2663dd5bee2
-- name    : P2M_UpperTheory_V_Fb_uTR___e2663dd5bee2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:57:11.496263+00:00
-- url     : https://prove2.me/theorems/da5cf677-bb0d-5278-8cf3-8f8453fd1685
-- title:
--   P2 M Upper Theory V Fb u TR   e2663dd5bee2: P2 M Upper Theory V Fb u TR   e2663dd5bee2
-- statement:
--   The P2 M Upper Theory V Fb u TR   e2663dd5bee2 construction uses the P2 M Upper Theory V Fb u TR   e2663dd5bee2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/CoeSmEqSymm.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/CoeSmEqSymm.lean#L32-L48

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
import Definitions.hex_ce.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ContDiffChartOfIsArchSmooth
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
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

theorem P2M_UpperTheory_V_Fb_uTR___e2663dd5bee2 (X : TR.Lie E a) : uTR E a (UniversalEnvelopingAlgebra.ι ℝ (lieEq E a X)) = TR.lie E a X := by sorry

alias «UpperTheory».«V».«Fb».«uTR_ι» := P2M_UpperTheory_V_Fb_uTR___e2663dd5bee2
