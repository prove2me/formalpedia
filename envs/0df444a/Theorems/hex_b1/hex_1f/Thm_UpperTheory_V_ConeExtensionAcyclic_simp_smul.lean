-- Prove2me | Theorems.hex_b1.hex_1f.Thm_UpperTheory_V_ConeExtensionAcyclic_simp_smul
-- name    : UpperTheory.V.ConeExtensionAcyclic.simp_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:24.737287+00:00
-- url     : https://prove2.me/theorems/b11fd611-2cd0-5dee-ba3d-efea2f13966d
-- title:
--   Cone Extension Acyclic: simp smul
-- statement:
--   The Cone Extension Acyclic construction uses the simp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/SimpSmul.lean#L5-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/SimpSmul.lean#L5-L47

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_af.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_SimpSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.simp_smul :
    ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Y → E →L[ℝ] ℝ} {T : Set E} (g : E ≃L[ℝ] E) (π : Y ≃ Y), (∀ y h, q (π y) (g h) = q y h) → (∀ k, g k ∈ T ↔ k ∈ T) → (∀ h, IsVert q h → IsVert q (g h)) ∧ ∀ (n : ℕ) (t t' : Fin n → Vert q), (∀ j, (t' j).1 = g (t j).1) → t ∈ simp q T n → t' ∈ simp q T n := by sorry
