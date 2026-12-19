-- Prove2me | Theorems.hex_6d.hex_1f.Thm_GroundTheory_PAdicHodge_WAFrac_map_map_ne_zero
-- name    : GroundTheory.PAdicHodge.WAFrac.map_map_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:18:31.985208+00:00
-- url     : https://prove2.me/theorems/6d1feebd-534f-5cf7-9a67-d17f9cfd0558
-- title:
--   WAFrac: map map ne zero
-- statement:
--   The WAFrac construction uses the map map ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L40-L42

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

theorem GroundTheory.PAdicHodge.WAFrac.map_map_ne_zero {R E : Type*} [CommRing R] [CommRing E] (ι : R →+* E) (hι : Function.Injective ι)
    (g : R →+* R) (hg : Function.Injective g) {b : R} (hb : b ≠ 0) : ι (g b) ≠ 0 := by sorry
