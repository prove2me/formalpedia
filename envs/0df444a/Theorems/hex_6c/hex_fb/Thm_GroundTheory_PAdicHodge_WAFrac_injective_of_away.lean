-- Prove2me | Theorems.hex_6c.hex_fb.Thm_GroundTheory_PAdicHodge_WAFrac_injective_of_away
-- name    : GroundTheory.PAdicHodge.WAFrac.injective_of_away
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:18:40.275913+00:00
-- url     : https://prove2.me/theorems/6cfbc8e1-876d-5036-af89-cf434e87fa82
-- title:
--   WAFrac: injective of away
-- statement:
--   The WAFrac construction uses the injective of away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L26-L38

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

theorem GroundTheory.PAdicHodge.WAFrac.injective_of_away {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (t : R)
    [IsLocalization.Away t S] (hinj : Function.Injective (algebraMap R S)) (fR : R →+* R) (fS : S →+* S)
    (hf : ∀ x, fS (algebraMap R S x) = algebraMap R S (fR x)) (hfR : Function.Injective fR) :
    Function.Injective fS := by sorry
