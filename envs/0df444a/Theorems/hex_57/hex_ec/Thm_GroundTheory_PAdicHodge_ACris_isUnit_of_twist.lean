-- Prove2me | Theorems.hex_57.hex_ec.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_twist
-- name    : GroundTheory.PAdicHodge.ACris.isUnit_of_twist
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:37:29.531499+00:00
-- url     : https://prove2.me/theorems/57ecd35a-5d22-5af8-8d5a-58dd9a94746f
-- title:
--   ACris: is Unit of twist
-- statement:
--   The ACris construction uses the is Unit of twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigen.lean#L196-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigen.lean#L196-L238

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open GroundTheory.LocalField EigenWitt EigenChar
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 3200000

theorem GroundTheory.PAdicHodge.ACris.isUnit_of_twist {L : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] L]
    {b : BCris hε} (hb0 : b ≠ 0) {i : ℤ} {u : 𝔹ˣ}
    (hyu : iotaB hε hζ b = algebraMap 𝔹 𝔹dR (fontaineT ε hε) ^ i * algebraMap 𝔹 𝔹dR (u : 𝔹))
    {f : ℕ} (hf : 0 < f) {c : (AInf ℂ_[p] p)ˣ} {ψ : Gal(PadicAlgCl p/L) → ℚ_[p]ˣ}
    (huL : ∀ σ : Gal(PadicAlgCl p/L), σ • (u : 𝔹) = algebraMap ℚ_[p] 𝔹 (ψ σ) * u)
    (hc : ∀ σ : Gal(PadicAlgCl p/L), ∃ z : ℤ_[p], (z : ℚ_[p]) = ((ψ σ : ℚ_[p]ˣ) : ℚ_[p]) ^ f ∧
      σ • (c : AInf ℂ_[p] p) = IsPerfectoidField.padicIntToWitt p z * (c : AInf ℂ_[p] p)) :
    IsUnit b := by sorry
