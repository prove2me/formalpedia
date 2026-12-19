-- Prove2me | Theorems.hex_86.hex_37.Thm_GroundTheory_PAdicHodge_ACris_eq_sum_kummerCocycle_of_sub_sum_eq
-- name    : GroundTheory.PAdicHodge.ACris.eq_sum_kummerCocycle_of_sub_sum_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:07:35.989139+00:00
-- url     : https://prove2.me/theorems/863710ac-edb4-5b86-be21-1037faa6bcb3
-- title:
--   ACris: eq sum kummer Cocycle of sub sum eq
-- statement:
--   The ACris construction uses the eq sum kummer Cocycle of sub sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L192-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L192-L208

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
set_option maxHeartbeats 8000000

theorem GroundTheory.PAdicHodge.ACris.eq_sum_kummerCocycle_of_sub_sum_eq {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) (c : Gal(PadicAlgCl p/K) → ℚ_[p])
    {y : BCris hε}
    (hy : ∀ σ, galB hε σ y - y = algebraMap ℚ_[p] (BCris hε) (c σ) * periodTCris hε)
    {n : ℕ} (f : Fin n → ℚ_[p]) (x : Fin n → 𝒪♭) (hx0 : ∀ i, x i ≠ 0)
    (hfix : ∀ i, ∀ σ : Gal(PadicAlgCl p/K),
      σ • ((PreTilt.untilt (x i) : 𝒪) : ℂ_[p]) = ((PreTilt.untilt (x i) : 𝒪) : ℂ_[p]))
    (hx : ∀ i, PreTilt.untilt (x i) - 1 ∈ Ideal.span {(p : 𝒪)}) (l : ℚ_[p])
    (hl : y - ∑ i, algebraMap ℚ_[p] (BCris hε) (f i) * logTeichB hε (hx i) =
      algebraMap ℚ_[p] (BCris hε) l * periodTCris hε) (σ : Gal(PadicAlgCl p/K)) :
    c σ = ∑ i, f i * (kummerCocycle hε hζ (hx0 i) (hfix i) σ : ℚ_[p]) +
      l * (((cycloChar K σ : ℤ_[p]) : ℚ_[p]) - 1) := by sorry
