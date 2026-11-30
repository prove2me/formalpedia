-- Prove2me | Theorems.hex_54.hex_95.Thm_UpperTheory_V_ConeExtensionAcyclic_simp_span
-- name    : UpperTheory.V.ConeExtensionAcyclic.simp_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:18:33.279828+00:00
-- url     : https://prove2.me/theorems/5495984d-265c-4623-b567-dc2e97fad0f4
-- title:
--   Cone Extension Acyclic: simp span
-- statement:
--   The Cone Extension Acyclic construction uses the simp span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/SimpSpan.lean#L6-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/SimpSpan.lean#L6-L48

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_62.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_Perturb
import Definitions.hex_8f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_SimpSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.simp_span :
    ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Y → E →L[ℝ] ℝ} {T : Set E}, LocFin q → ∀ (n : ℕ) (t : Fin (n + 1) → Vert q), t ∈ simp q T (n + 1) → ∀ k ∈ T, (∀ y, (∀ j, q y (t j).1 = 1) → q y k = 0) → k = 0 := by sorry
