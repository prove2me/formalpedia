-- Prove2me | Theorems.hex_89.hex_6f.Thm_GlobalTheory_IsoPull_Tj_map
-- name    : GlobalTheory.IsoPull.Tj_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:11:31.659213+00:00
-- url     : https://prove2.me/theorems/896f5c9c-643d-5f05-9351-dde19177f612
-- title:
--   Iso Pull: Tj map
-- statement:
--   The Iso Pull construction uses the Tj map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BaseChangeIsomorphicFields.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BaseChangeIsomorphicFields.lean#L41-L61

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseChangeIsomorphicFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open scoped ContDiff
open GlobalTheory GlobalTheory.IsoPull
open Formalism.UG GlobalTheory.LFun GlobalTheory.PRep

theorem GlobalTheory.IsoPull.Tj_map {F F' : Type} [Field F] [Field F'] {n : ℕ} (c : F ≃+* F') {O : Subring F} {O' : Subring F'}
    (hK : ∀ g, g ∈ GLint (Fin n) O ↔ Units.mapEquiv c.mapMatrix.toMulEquiv g ∈ GLint (Fin n) O') (ϖ : Fˣ) (j : ℕ)
    (g : GL (Fin n) F) : Tj ℂ n O' (c ϖ) j (Units.mapEquiv c.mapMatrix.toMulEquiv g) = Tj ℂ n O ϖ j g := by sorry
