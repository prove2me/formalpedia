-- Prove2me | Theorems.hex_a5.hex_a7.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_galB_eigen
-- name    : GroundTheory.PAdicHodge.ACris.isUnit_of_galB_eigen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:29:06.321199+00:00
-- url     : https://prove2.me/theorems/a5a76dc1-840f-5474-9db9-0bd79f9930a4
-- title:
--   ACris: is Unit of gal B eigen
-- statement:
--   The ACris construction uses the is Unit of gal B eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegularFinal.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegularFinal.lean#L22-L26

import Mathlib
import Definitions.hex_ad.hex_71.Def_GroundTheory_PAdicHodge_BCrisRegularSenTate
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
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
open Module
variable {p : ℕ} [hp : Fact p.Prime]
open GroundTheory.PAdicHodge.ACris
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hζ

theorem GroundTheory.PAdicHodge.ACris.isUnit_of_galB_eigen {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
    {b : BCris hε} (hb0 : b ≠ 0)
    (hb : ∀ σ : Gal(PadicAlgCl p/K), ∃ q : ℚ_[p], galB hε σ b = algebraMap ℚ_[p] (BCris hε) q * b) :
    IsUnit b := by sorry
