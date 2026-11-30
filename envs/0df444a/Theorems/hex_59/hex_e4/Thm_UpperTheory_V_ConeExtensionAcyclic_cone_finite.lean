-- Prove2me | Theorems.hex_59.hex_e4.Thm_UpperTheory_V_ConeExtensionAcyclic_cone_finite
-- name    : UpperTheory.V.ConeExtensionAcyclic.cone_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:18:51.053657+00:00
-- url     : https://prove2.me/theorems/59e4a4aa-afd7-4e8e-bd1a-2c8a71290031
-- title:
--   Cone Extension Acyclic: cone finite
-- statement:
--   The Cone Extension Acyclic construction uses the cone finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/ConeFinite.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/ConeFinite.lean#L7-L37

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_35.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_Sublevel
import Definitions.hex_f9.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_VertFinite
import Definitions.hex_f1.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_ConeFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.cone_finite :
    ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : Y → E →L[ℝ] ℝ} {T : Set E}, Good q T → ∀ s : Set (E →L[ℝ] ℝ), s.Finite → s ⊆ posDual T → {v : Vert q | (convexHull ℝ s ∩ normalCone q v.1).Nonempty}.Finite := by sorry
