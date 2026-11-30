-- Prove2me | Theorems.hex_4c.hex_0b.Thm_Formalism_MainNotions_PlaneGram_Br_sum_single_inj
-- name    : Formalism.MainNotions.PlaneGram.Br.sum_single_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:57:02.643808+00:00
-- url     : https://prove2.me/theorems/4c0bfd21-872d-5e85-9a8b-c4b102e6e203
-- title:
--   Br: sum single inj
-- statement:
--   The Br construction uses the sum single inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L389-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L389-L396

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)

theorem Formalism.MainNotions.PlaneGram.Br.sum_single_inj {α β : Type} [DecidableEq α] (u : α → β) (hu : Function.Injective u) (s : Finset α) (e : α → ℕ) :
    (∀ v0, (∑ v ∈ s, Finsupp.single (u v) (e v)) (u v0) = if v0 ∈ s then e v0 else 0) ∧
      ∀ x, x ∉ Set.range u → (∑ v ∈ s, Finsupp.single (u v) (e v)) x = 0 := by sorry
