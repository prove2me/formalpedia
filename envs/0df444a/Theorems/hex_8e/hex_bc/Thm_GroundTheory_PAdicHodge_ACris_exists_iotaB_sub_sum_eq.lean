-- Prove2me | Theorems.hex_8e.hex_bc.Thm_GroundTheory_PAdicHodge_ACris_exists_iotaB_sub_sum_eq
-- name    : GroundTheory.PAdicHodge.ACris.exists_iotaB_sub_sum_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:09:14.383738+00:00
-- url     : https://prove2.me/theorems/8ebcc317-ca6e-5e05-8130-3fad5613eec7
-- title:
--   ACris: exists iota B sub sum eq
-- statement:
--   The ACris construction uses the exists iota B sub sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L161-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L161-L188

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

theorem GroundTheory.PAdicHodge.ACris.exists_iotaB_sub_sum_eq {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) {y : BCris hε} {k : PadicAlgCl p}
    (hk : iotaB hε hζ y = algebraMap 𝔹 𝔹dR (uBdR p + algClToBdR p k)) {n : ℕ} (f : Fin n → ℚ_[p])
    (g : Fin n → PadicAlgCl p) (hfg : ∑ i, f i • g i = k) (x : Fin n → 𝒪♭)
    (hx : ∀ i, PreTilt.untilt (x i) - 1 ∈ Ideal.span {(p : 𝒪)})
    (hθ : ∀ i, ((theta ℂ_[p] p (logTeich (hx i)) : 𝒪) : ℂ_[p]) = ((g i : PadicAlgCl p) : ℂ_[p])) :
    ∃ b : 𝔹, iotaB hε hζ (y - ∑ i, algebraMap ℚ_[p] (BCris hε) (f i) * logTeichB hε (hx i)) =
      algebraMap 𝔹 𝔹dR b ∧ thetaAlgHom p b = 0 := by sorry
