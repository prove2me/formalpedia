-- Prove2me | Theorems.hex_93.hex_c5.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_galB_eigen_of_finiteIndex
-- name    : GroundTheory.PAdicHodge.ACris.isUnit_of_galB_eigen_of_finiteIndex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:58:47.210338+00:00
-- url     : https://prove2.me/theorems/93c54785-ebb8-561b-ba7e-aa0e9bc08aa6
-- title:
--   ACris: is Unit of gal B eigen of finite Index
-- statement:
--   The ACris construction uses the is Unit of gal B eigen of finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracNorm.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracNorm.lean#L74-L79

import Mathlib
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_34.hex_72.Def_GroundTheory_PAdicHodge_WAFracNorm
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
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

theorem GroundTheory.PAdicHodge.ACris.isUnit_of_galB_eigen_of_finiteIndex [FiniteDimensional ℚ_[p] K]
    (H : Subgroup Gal(PadicAlgCl p/K)) [H.FiniteIndex] {b : BCris hε} (hb0 : b ≠ 0)
    (hb : ∀ σ ∈ H, ∃ q : ℚ_[p], galB hε σ b = algebraMap ℚ_[p] (BCris hε) q * b) : IsUnit b := by sorry
