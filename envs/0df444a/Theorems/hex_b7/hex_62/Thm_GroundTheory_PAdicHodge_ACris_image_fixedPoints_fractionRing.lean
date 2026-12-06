-- Prove2me | Theorems.hex_b7.hex_62.Thm_GroundTheory_PAdicHodge_ACris_image_fixedPoints_fractionRing
-- name    : GroundTheory.PAdicHodge.ACris.image_fixedPoints_fractionRing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:16:33.313697+00:00
-- url     : https://prove2.me/theorems/b7626c22-20ab-5285-ace9-86cc7588e5c7
-- title:
--   ACris: image fixed Points fraction Ring
-- statement:
--   The ACris construction uses the image fixed Points fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFixed.lean#L72-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFixed.lean#L72-L84

import Mathlib
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris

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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

theorem GroundTheory.PAdicHodge.ACris.image_fixedPoints_fractionRing [FiniteDimensional ℚ_[p] K] :
    letI := isDomain_bCris hε hζ
    letI := galBAction (K := K) hε
    letI := IsFractionRing.mulSemiringAction Gal(PadicAlgCl p/K) (BCris hε) (FractionRing (BCris hε))
    algebraMap (BCris hε) (FractionRing (BCris hε)) ''
        MulAction.fixedPoints Gal(PadicAlgCl p/K) (BCris hε) =
      MulAction.fixedPoints Gal(PadicAlgCl p/K) (FractionRing (BCris hε)) := by sorry
