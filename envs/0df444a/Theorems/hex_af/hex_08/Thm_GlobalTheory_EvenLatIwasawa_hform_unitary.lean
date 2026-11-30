-- Prove2me | Theorems.hex_af.hex_08.Thm_GlobalTheory_EvenLatIwasawa_hform_unitary
-- name    : GlobalTheory.EvenLatIwasawa.hform_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:28.109803+00:00
-- url     : https://prove2.me/theorems/af083736-bd9e-4444-bb38-0628649d4bbb
-- title:
--   Even Lat Iwasawa: hform unitary
-- statement:
--   The Even Lat Iwasawa construction uses the hform unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L38-L40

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

theorem GlobalTheory.EvenLatIwasawa.hform_unitary {k : GL (Fin n) A} (hk : k ∈ UJ σ J) (u v : Fin n → A) :
    hform σ J (k.1 *ᵥ u) (k.1 *ᵥ v) = hform σ J u v := by sorry
