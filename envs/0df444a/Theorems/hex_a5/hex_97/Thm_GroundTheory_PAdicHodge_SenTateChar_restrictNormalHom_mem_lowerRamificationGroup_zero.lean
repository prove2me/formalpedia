-- Prove2me | Theorems.hex_a5.hex_97.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictNormalHom_mem_lowerRamificationGroup_zero
-- name    : GroundTheory.PAdicHodge.SenTateChar.restrictNormalHom_mem_lowerRamificationGroup_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:47:20.729643+00:00
-- url     : https://prove2.me/theorems/a5977e54-13b3-59bc-9a1f-4514f6af2f5a
-- title:
--   Sen Tate Char: restrict Normal Hom mem lower Ramification Group zero
-- statement:
--   The Sen Tate Char construction uses the restrict Normal Hom mem lower Ramification Group zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean#L30-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean#L30-L59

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

theorem GroundTheory.PAdicHodge.SenTateChar.restrictNormalHom_mem_lowerRamificationGroup_zero (M : IntermediateField K (PadicAlgCl p))
    [FiniteDimensional K M] [Normal K M] {τ : Gal(PadicAlgCl p/K)} (hτ : τ ∈ inertiaGal K) :
    AlgEquiv.restrictNormalHom M τ ∈ lowerRamificationGroup K M 0 := by sorry
