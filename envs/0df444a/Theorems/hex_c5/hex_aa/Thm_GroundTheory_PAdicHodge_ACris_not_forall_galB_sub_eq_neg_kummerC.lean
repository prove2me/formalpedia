-- Prove2me | Theorems.hex_c5.hex_aa.Thm_GroundTheory_PAdicHodge_ACris_not_forall_galB_sub_eq_neg_kummerC
-- name    : GroundTheory.PAdicHodge.ACris.not_forall_galB_sub_eq_neg_kummerC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:07:34.543096+00:00
-- url     : https://prove2.me/theorems/c5aadc48-f303-5570-a0c0-087525d86e51
-- title:
--   ACris: not forall gal B sub eq neg kummer C
-- statement:
--   The ACris construction uses the not forall gal B sub eq neg kummer C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L240-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L240-L248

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
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.not_forall_galB_sub_eq_neg_kummerC [FiniteDimensional ℚ_[p] K] {ε : 𝒪♭}
    (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1)
    (u : BCris hε) :
    ¬ ∀ σ : Gal(PadicAlgCl p/K), galB hε σ u - u =
      -(algebraMap ℚ_[p] (BCris hε) (kummerC hε hζ σ : ℚ_[p]) * periodTCris hε) := by sorry
