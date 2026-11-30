-- Prove2me | Theorems.hex_a1.hex_13.Thm_GlobalTheory_GenericOrder_card_quot_le
-- name    : GlobalTheory.GenericOrder.card_quot_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:18:21.049644+00:00
-- url     : https://prove2.me/theorems/a1138420-7c17-4e32-a73c-9aaf363da094
-- title:
--   Generic Order: card quot le
-- statement:
--   The Generic Order construction uses the card quot le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfSpan.lean#L32-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfSpan.lean#L32-L125

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.GenericOrder

theorem GlobalTheory.GenericOrder.card_quot_le {R W : Type} [CommRing R] [IsDedekindDomain R] [AddCommGroup W] [Module R W]
    (hR : ¬ IsField R) (g : R) [Finite (R ⧸ Ideal.span {g})] {n : ℕ}
    (B U M : Submodule R W) (w : Fin n → W) (hw : ∀ b, g • w b ∈ U) (hwM : ∀ b, w b ∈ M)
    (hM : M ≤ U ⊔ Submodule.span R (Set.range w))
    (h : ∀ P : HeightOneSpectrum R,
      (g ∈ P.asIdeal → (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal B = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal M)) ∧
      (g ∉ P.asIdeal → (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal B = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal U))) :
    Nat.card (B ⧸ U.comap B.subtype) ≤ Nat.card (R ⧸ Ideal.span {g}) ^ n := by sorry
