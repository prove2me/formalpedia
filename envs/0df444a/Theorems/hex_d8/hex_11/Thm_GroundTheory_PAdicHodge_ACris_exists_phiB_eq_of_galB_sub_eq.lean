-- Prove2me | Theorems.hex_d8.hex_11.Thm_GroundTheory_PAdicHodge_ACris_exists_phiB_eq_of_galB_sub_eq
-- name    : GroundTheory.PAdicHodge.ACris.exists_phiB_eq_of_galB_sub_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:09:18.203572+00:00
-- url     : https://prove2.me/theorems/d8115e3f-b7c5-524e-95a5-336809f8dd4e
-- title:
--   ACris: exists phi B eq of gal B sub eq
-- statement:
--   The ACris construction uses the exists phi B eq of gal B sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L61-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L61-L83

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
set_option maxHeartbeats 4000000

theorem GroundTheory.PAdicHodge.ACris.exists_phiB_eq_of_galB_sub_eq [FiniteDimensional ℚ_[p] K] {ε : 𝒪♭}
    (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1)
    (c : Gal(PadicAlgCl p/K) → ℚ_[p]) {u : BCris hε}
    (hu : ∀ σ, galB hε σ u - u = algebraMap ℚ_[p] (BCris hε) (c σ) * periodTCris hε) :
    ∃ y : BCris hε, phiB hε y = (p : BCris hε) * y ∧
      ∀ σ, galB hε σ y - y = algebraMap ℚ_[p] (BCris hε) (c σ) * periodTCris hε := by sorry
