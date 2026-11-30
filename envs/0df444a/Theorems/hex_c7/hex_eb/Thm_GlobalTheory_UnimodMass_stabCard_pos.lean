-- Prove2me | Theorems.hex_c7.hex_eb.Thm_GlobalTheory_UnimodMass_stabCard_pos
-- name    : GlobalTheory.UnimodMass.stabCard_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T05:30:27.135243+00:00
-- url     : https://prove2.me/theorems/c7ebe5e4-17b7-46e6-923c-efcf95bae406
-- title:
--   Unimod Mass: stab Card pos
-- statement:
--   The Unimod Mass construction uses the stab Card pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteDcOfCover.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteDcOfCover.lean#L35-L39

import Mathlib
import Definitions.hex_19.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_DoubleCosetSetoidRelIffMem
import Definitions.hex_c6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDcOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnimodMass
variable {G : Type*} [Group G]

theorem GlobalTheory.UnimodMass.stabCard_pos {Γ K : Subgroup G} (t : G) (h : Finite {γ : Γ // t⁻¹ * (γ : G) * t ∈ K}) :
    0 < stabCard Γ K t := by sorry
