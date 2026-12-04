-- Prove2me | Theorems.hex_a0.hex_04.Thm_GroundTheory_PAdicHodge_ACris_eq_sum_of_sub_sum_eq
-- name    : GroundTheory.PAdicHodge.ACris.eq_sum_of_sub_sum_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:07:19.983988+00:00
-- url     : https://prove2.me/theorems/a004a883-5640-5c3e-987d-a261c37a57bd
-- title:
--   ACris: eq sum of sub sum eq
-- statement:
--   The ACris construction uses the eq sum of sub sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L35-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L35-L55

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {R : Type*} [CommRing R]

theorem GroundTheory.PAdicHodge.ACris.eq_sum_of_sub_sum_eq (A : ℚ_[p] →+* R) (hA : Function.Injective A) (g : R →+* R)
    (hgA : ∀ q, g (A q) = A q) {t : R} (ht : IsUnit t) {χ c : ℚ_[p]} (hgt : g t = A χ * t)
    {y : R} (hy : g y - y = A c * t) {n : ℕ} (f κ : Fin n → ℚ_[p]) (L : Fin n → R)
    (hgL : ∀ i, g (L i) = L i + A (κ i) * t) {l : ℚ_[p]}
    (hl : y - ∑ i, A (f i) * L i = A l * t) : c = ∑ i, f i * κ i + l * (χ - 1) := by sorry
