-- Prove2me | Theorems.hex_ac.hex_ce.Thm_UpperTheory_ringKrullDim_eq_height_ker_section_add_one
-- name    : UpperTheory.ringKrullDim_eq_height_ker_section_add_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:03:10.622444+00:00
-- url     : https://prove2.me/theorems/acceb3a0-498c-50e6-a598-55141e0c5fb2
-- title:
--   Upper Theory: ring Krull Dim eq height ker section add one
-- statement:
--   The Upper Theory construction uses the ring Krull Dim eq height ker section add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/RingKrullDimEqHeightKerSectionAddOne.lean#L30-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/RingKrullDimEqHeightKerSectionAddOne.lean#L30-L63

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_48.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RingKrullDimMvPowerSeriesFinField
import Definitions.hex_10.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsFiniteInjectiveMvPowerSeriesCompatibleSect
import Definitions.hex_18.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegrallyClosedPowerSeries
import Definitions.hex_64.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RingKrullDimEqHeightKerSectionAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg

theorem UpperTheory.ringKrullDim_eq_height_ker_section_add_one :
    ∀ (O S : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CommRing S] [IsDomain S] [Algebra O S] [IsCO O S] (x : S →ₐ[O] O), ringKrullDim S = ((RingHom.ker x).height : WithBot ℕ∞) + 1 := by sorry
