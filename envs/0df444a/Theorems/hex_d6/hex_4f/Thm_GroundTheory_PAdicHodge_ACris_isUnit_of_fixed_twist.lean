-- Prove2me | Theorems.hex_d6.hex_4f.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_fixed_twist
-- name    : GroundTheory.PAdicHodge.ACris.isUnit_of_fixed_twist
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:37:37.734729+00:00
-- url     : https://prove2.me/theorems/d64f4d18-0c67-5bfd-a44b-a387b031ebd5
-- title:
--   ACris: is Unit of fixed twist
-- statement:
--   The ACris construction uses the is Unit of fixed twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigen.lean#L165-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigen.lean#L165-L191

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

theorem GroundTheory.PAdicHodge.ACris.isUnit_of_fixed_twist {R F G : Type*} [CommRing R] [IsDomain R] [Field F] [Group G]
    [MulSemiringAction G F] (g : R →+* F) (hg : Function.Injective g) (act : G → R → R)
    (hequiv : ∀ σ y, g (act σ y) = σ • g y)
    (hunit : ∀ B : R, B ≠ 0 → (∀ σ, act σ B = B) → IsUnit B)
    {b : R} (hb0 : b ≠ 0) {f : ℕ} (hf : 0 < f) (c T : Rˣ) (n : ℤ)
    (hfix : ∀ σ : G, σ • (g b ^ f * (g ↑c)⁻¹ * g ↑T ^ n) = g b ^ f * (g ↑c)⁻¹ * g ↑T ^ n) :
    IsUnit b := by sorry
