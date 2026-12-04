-- Prove2me | Theorems.hex_97.hex_6a.Thm_GroundTheory_PAdicHodge_ACris_exists_twist_of_finite_image
-- name    : GroundTheory.PAdicHodge.ACris.exists_twist_of_finite_image
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:37:15.952707+00:00
-- url     : https://prove2.me/theorems/976a85ee-4f1c-596e-b9f2-a8fbfe5005c6
-- title:
--   ACris: exists twist of finite image
-- statement:
--   The ACris construction uses the exists twist of finite image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigen.lean#L95-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigen.lean#L95-L125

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

theorem GroundTheory.PAdicHodge.ACris.exists_twist_of_finite_image {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : ℂ_[p]} (hx0 : x ≠ 0) (ψ : Gal(PadicAlgCl p/K) →* ℚ_[p]ˣ)
    (hψc : Continuous ψ) (hψx : ∀ σ, σ • x = algebraMap ℚ_[p] ℂ_[p] (ψ σ) * x)
    (hfin : (ψ '' {σ | ∀ u ∈ unramifiedClosure p, σ u = u}).Finite) :
    ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), ∃ hKL : K ≤ L, FiniteDimensional ℚ_[p] L ∧
      ∃ (f : ℕ) (c : (AInf ℂ_[p] p)ˣ), 0 < f ∧
        ∀ σ : Gal(PadicAlgCl p/L), ∃ z : ℤ_[p],
          (z : ℚ_[p]) = ((ψ (galRes hKL σ) : ℚ_[p]ˣ) : ℚ_[p]) ^ f ∧
          σ • (c : AInf ℂ_[p] p) = IsPerfectoidField.padicIntToWitt p z * (c : AInf ℂ_[p] p) := by sorry
