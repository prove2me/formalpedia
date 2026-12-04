-- Prove2me | Theorems.hex_cb.hex_d0.Thm_GroundTheory_PAdicHodge_SenTateChar_artinImage_ne_bot
-- name    : GroundTheory.PAdicHodge.SenTateChar.artinImage_ne_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:48:03.27221+00:00
-- url     : https://prove2.me/theorems/cbd04b45-26e7-53e5-ab85-114706889df8
-- title:
--   Sen Tate Char: artin Image ne bot
-- statement:
--   The Sen Tate Char construction uses the artin Image ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean#L61-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean#L61-L90

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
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
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}

theorem GroundTheory.PAdicHodge.SenTateChar.artinImage_ne_bot (hη : Continuous η) {τ : Gal(PadicAlgCl p/K)} (hτ : τ ∈ inertiaGal K)
    (hτ2 : η τ ∈ unitsOneAdd p 2) (hτ1 : η τ ≠ 1) (n : ℕ) : artinImage K η n ≠ ⊥ := by sorry
