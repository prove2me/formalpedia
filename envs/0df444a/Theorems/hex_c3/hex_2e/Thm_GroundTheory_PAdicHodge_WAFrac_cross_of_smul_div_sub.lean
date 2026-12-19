-- Prove2me | Theorems.hex_c3.hex_2e.Thm_GroundTheory_PAdicHodge_WAFrac_cross_of_smul_div_sub
-- name    : GroundTheory.PAdicHodge.WAFrac.cross_of_smul_div_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:19:12.18583+00:00
-- url     : https://prove2.me/theorems/c32e5429-28ba-5017-be8e-76a925a88d43
-- title:
--   WAFrac: cross of smul div sub
-- statement:
--   The WAFrac construction uses the cross of smul div sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L54-L61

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

theorem GroundTheory.PAdicHodge.WAFrac.cross_of_smul_div_sub {R E G : Type*} [CommRing R] [Field E] [Group G] [MulSemiringAction G E]
    (ι : R →+* E) (hι : Function.Injective ι) (g : G → R →+* R) (hιg : ∀ σ x, ι (g σ x) = σ • ι x)
    {a b T : R} (σ : G) (hb : ι b ≠ 0) (hgb : ι (g σ b) ≠ 0) (h : σ • (ι a / ι b) - ι a / ι b = ι T) :
    g σ a * b - a * g σ b = T * g σ b * b := by sorry
