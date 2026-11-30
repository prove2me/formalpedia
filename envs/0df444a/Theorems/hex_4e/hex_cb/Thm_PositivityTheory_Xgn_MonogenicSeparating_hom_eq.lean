-- Prove2me | Theorems.hex_4e.hex_cb.Thm_PositivityTheory_Xgn_MonogenicSeparating_hom_eq
-- name    : PositivityTheory.Xgn.MonogenicSeparating.hom_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:38:15.917446+00:00
-- url     : https://prove2.me/theorems/4ecb3b6a-889c-533c-8be2-b0e7c68b26d1
-- title:
--   Monogenic Separating: hom eq
-- statement:
--   The Monogenic Separating construction uses the hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L102-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L102-L141

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct

theorem PositivityTheory.Xgn.MonogenicSeparating.hom_eq {O B : Type} [CommRing O] [CommRing B] (P : Ideal O) (π : O)
    (hsep : ∀ a : O, ∃ h : ℤ[X], aeval a h ∈ P ∧ aeval a (derivative h) ∉ P)
    (hπ : ∀ b ∈ P, ∃ t, t ∉ P ∧ π ∣ t * b)
    (φ ψ : O →+* B) (h0 : φ π = 0) (h1 : ∀ b ∈ P, ψ b = 0) (h2 : ∀ b, b ∉ P → IsUnit (ψ b))
    (h3 : ∀ a, IsNilpotent (φ a - ψ a)) (a : O) : φ a = ψ a := by sorry
