-- Prove2me | Theorems.hex_5f.hex_4f.Thm_GlobalTheory_LKTrip_hermStar_mul_eq_iff
-- name    : GlobalTheory.LKTrip.hermStar_mul_eq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:55:38.293577+00:00
-- url     : https://prove2.me/theorems/5f4f48cb-7416-4cf1-b999-55dd8b8f935a
-- title:
--   LKTrip: herm Star mul eq iff
-- statement:
--   The LKTrip construction uses the herm Star mul eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L735-L755
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L735-L755

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
attribute [instance] HTGroup.fieldF HTGroup.numF HTGroup.cmF HTGroup.ringC HTGroup.algC HTGroup.algQC
  HTGroup.towerC HTGroup.finC HTGroup.centralC HTGroup.simpleC
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {n : ℕ}

theorem GlobalTheory.LKTrip.hermStar_mul_eq_iff {H : Matrix (Fin n) (Fin n) F}
    (hH : (H.map (IsCMField.complexConj F : F →+* F))ᵀ = H) (hdet : H.det ≠ 0) {c : F} (hc : c ≠ 0)
    (g : Matrix (Fin n) (Fin n) F) :
    g * (hermStar H hdet g).unop = c • 1 ↔ gᵀ * H * g.map (IsCMField.complexConj F : F →+* F) = c • H := by sorry
