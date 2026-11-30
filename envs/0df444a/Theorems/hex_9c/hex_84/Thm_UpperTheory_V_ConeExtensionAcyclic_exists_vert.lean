-- Prove2me | Theorems.hex_9c.hex_84.Thm_UpperTheory_V_ConeExtensionAcyclic_exists_vert
-- name    : UpperTheory.V.ConeExtensionAcyclic.exists_vert
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:18:38.455681+00:00
-- url     : https://prove2.me/theorems/9c84345e-0a2d-447d-94b1-a27703df6b04
-- title:
--   Cone Extension Acyclic: exists vert
-- statement:
--   The Cone Extension Acyclic construction uses the exists vert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/ExistsVert.lean#L7-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/ExistsVert.lean#L7-L45

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_35.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_Sublevel
import Definitions.hex_62.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_Perturb
import Definitions.hex_33.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_ExistsVert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.exists_vert :
    ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : Y → E →L[ℝ] ℝ} {T : Set E}, Good q T → ∀ x ∈ posDual T, ∃ v : Vert q, x ∈ normalCone q v.1 := by sorry
