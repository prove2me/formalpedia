-- Prove2me | Theorems.hex_ba.hex_47.Thm_GlobalTheory_GO_EighthRoots_exists_fields_ok_eleven
-- name    : GlobalTheory.GO.EighthRoots.exists_fields_ok_eleven
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:09:09.148507+00:00
-- url     : https://prove2.me/theorems/ba477dda-c0a9-5c22-a00c-9e78d5a95045
-- title:
--   Eighth Roots: exists fields ok eleven
-- statement:
--   The Eighth Roots construction uses the exists fields ok eleven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFieldsOkEleven.lean#L171-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFieldsOkEleven.lean#L171-L227

import Mathlib
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.EighthRoots

theorem GlobalTheory.GO.EighthRoots.exists_fields_ok_eleven :
    ∃ X : Fields, X.Ok ∧ X.f = 2 ∧ IsGalois ℚ X.E ∧ (∀ s t : X.E ≃ₐ[ℚ] X.E, s * t = t * s) ∧
      Algebra.IsUnramifiedIn (𝓞 X.E) (Ideal.span {((11 : ℕ) : ℤ)}) ∧ (Ideal.span {((11 : ℕ) : 𝓞 X.Kq)}).IsPrime ∧
      ∀ Q : HeightOneSpectrum (𝓞 X.E), ((11 : ℕ) : 𝓞 X.E) ∈ Q.asIdeal → Q ≠ conjPrime₂ Q := by sorry
