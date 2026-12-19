-- Prove2me | Theorems.hex_53.hex_63.Thm_GroundTheory_PAdicHodge_WAFrac_exists_fixed_of_cross
-- name    : GroundTheory.PAdicHodge.WAFrac.exists_fixed_of_cross
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:18:48.528968+00:00
-- url     : https://prove2.me/theorems/5363fcca-e316-5d43-9868-c16931279607
-- title:
--   WAFrac: exists fixed of cross
-- statement:
--   The WAFrac construction uses the exists fixed of cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L89-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L89-L104

import Mathlib
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_40.hex_29.Def_GroundTheory_PAdicHodge_WAFracB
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 4000000
include hζ

theorem GroundTheory.PAdicHodge.WAFrac.exists_fixed_of_cross [FiniteDimensional ℚ_[p] K] (x y : BCris hε) (hy : y ≠ 0)
    (h : ∀ σ : Gal(PadicAlgCl p/K), galB hε σ x * y = x * galB hε σ y) :
    ∃ z : BCris hε, (∀ σ : Gal(PadicAlgCl p/K), galB hε σ z = z) ∧ x = z * y := by sorry
