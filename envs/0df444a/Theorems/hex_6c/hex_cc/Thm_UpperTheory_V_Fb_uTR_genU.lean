-- Prove2me | Theorems.hex_6c.hex_cc.Thm_UpperTheory_V_Fb_uTR_genU
-- name    : UpperTheory.V.Fb.uTR_genU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:16:33.167686+00:00
-- url     : https://prove2.me/theorems/6ccc4130-294c-5641-981c-ea5862025d43
-- title:
--   Fb: u TR gen U
-- statement:
--   The Fb construction uses the u TR gen U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/CoeSmEqSymm.lean#L59-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/CoeSmEqSymm.lean#L59-L59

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

theorem UpperTheory.V.Fb.uTR_genU (v : InfinitePlace E) (i j : Fin a) : uTR E a (genU v i j) = TR.Eop v i j := by sorry
