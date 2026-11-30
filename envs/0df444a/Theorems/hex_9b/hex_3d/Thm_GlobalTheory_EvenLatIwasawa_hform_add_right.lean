-- Prove2me | Theorems.hex_9b.hex_3d.Thm_GlobalTheory_EvenLatIwasawa_hform_add_right
-- name    : GlobalTheory.EvenLatIwasawa.hform_add_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:48.504858+00:00
-- url     : https://prove2.me/theorems/9b3d36ed-ee7f-58be-b805-817d015a851c
-- title:
--   Even Lat Iwasawa: hform add right
-- statement:
--   The Even Lat Iwasawa construction uses the hform add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L14-L15

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}

theorem GlobalTheory.EvenLatIwasawa.hform_add_right (u v w : Fin n → A) : hform σ J u (v + w) = hform σ J u v + hform σ J u w := by sorry
