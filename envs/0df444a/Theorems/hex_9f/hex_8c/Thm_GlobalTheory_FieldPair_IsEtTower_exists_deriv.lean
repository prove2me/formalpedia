-- Prove2me | Theorems.hex_9f.hex_8c.Thm_GlobalTheory_FieldPair_IsEtTower_exists_deriv
-- name    : GlobalTheory.FieldPair.IsEtTower.exists_deriv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:52:41.914535+00:00
-- url     : https://prove2.me/theorems/9f8c57d5-d8aa-57b7-9890-5b9fdb30245b
-- title:
--   Is Et Tower: exists deriv
-- statement:
--   The Is Et Tower construction uses the exists deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L196-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L196-L241

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]

theorem GlobalTheory.FieldPair.IsEtTower.exists_deriv {cK : k →+* K} {R : Subring K} {cL : k →+* L} {T : Subring L}
    {r : ℕ} {ι : R →+* T} {ψ : T →+* R} {τ : Fin r → T} (h : IsEtTower cK R cL T ι ψ τ)
    (v : Fin r → R) : ∃ φ : T →+* DualNumber R, (∀ a, φ (ι a) = TrivSqZeroExt.inl a) ∧
      ∀ i, φ (τ i) = TrivSqZeroExt.inr (v i) := by sorry
