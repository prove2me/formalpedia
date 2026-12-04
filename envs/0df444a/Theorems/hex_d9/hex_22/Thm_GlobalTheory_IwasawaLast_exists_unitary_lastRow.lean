-- Prove2me | Theorems.hex_d9.hex_22.Thm_GlobalTheory_IwasawaLast_exists_unitary_lastRow
-- name    : GlobalTheory.IwasawaLast.exists_unitary_lastRow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:38:33.839414+00:00
-- url     : https://prove2.me/theorems/d9225f9e-1a5e-5739-a5f7-48573c65bdfc
-- title:
--   Iwasawa Last: exists unitary last Row
-- statement:
--   The Iwasawa Last construction uses the exists unitary last Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMirabolicScalarUnitaryDecompositionArchime.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMirabolicScalarUnitaryDecompositionArchime.lean#L7-L38

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_2d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMirabolicScalarUnitaryDecompositionArchime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix
open GlobalTheory GlobalTheory.IwasawaLast

theorem GlobalTheory.IwasawaLast.exists_unitary_lastRow {n : ℕ} (ℓ : Fin (n + 1) → ℂ) (hℓ : ℓ ≠ 0) :
    ∃ r : ℂ, r ≠ 0 ∧ ∃ k ∈ unitaryGroup (Fin (n + 1)) ℂ, ∀ l, ℓ l = r * k (Fin.last n) l := by sorry
