-- Prove2me | Theorems.hex_c8.hex_99.Thm_UpperTheory_V_ConeExtensionAcyclic_sublevel
-- name    : UpperTheory.V.ConeExtensionAcyclic.sublevel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:13:37.021498+00:00
-- url     : https://prove2.me/theorems/c899cf72-9b99-5c97-acab-839eb156058a
-- title:
--   Cone Extension Acyclic: sublevel
-- statement:
--   The Cone Extension Acyclic construction uses the sublevel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/Sublevel.lean#L5-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/Sublevel.lean#L5-L50

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_35.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_Sublevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.sublevel :
    ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : Y → E →L[ℝ] ℝ} {T : Set E}, Good q T → ∀ x ∈ posDual T, ∀ c : ℝ, IsCompact {h | h ∈ poly q ∧ x h ≤ c} := by sorry
