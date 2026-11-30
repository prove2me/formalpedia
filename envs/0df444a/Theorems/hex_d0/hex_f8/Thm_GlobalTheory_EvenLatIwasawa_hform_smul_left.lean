-- Prove2me | Theorems.hex_d0.hex_f8.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_left
-- name    : GlobalTheory.EvenLatIwasawa.hform_smul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:58:19.543239+00:00
-- url     : https://prove2.me/theorems/d0f8cf99-825a-4469-ac9b-2a730b3d5965
-- title:
--   Even Lat Iwasawa: hform smul left
-- statement:
--   The Even Lat Iwasawa construction uses the hform smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L23-L24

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

theorem GlobalTheory.EvenLatIwasawa.hform_smul_left (c : A) (u v : Fin n → A) : hform σ J (c • u) v = σ c * hform σ J u v := by sorry
