-- Prove2me | Theorems.hex_67.hex_11.Thm_GlobalTheory_CayleyUnitaryQuotient_mul_star_self
-- name    : GlobalTheory.CayleyUnitaryQuotient.mul_star_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:18:41.543669+00:00
-- url     : https://prove2.me/theorems/6711d839-9cfc-53da-8ff4-9dec025bbbf4
-- title:
--   Cayley Unitary Quotient: mul star self
-- statement:
--   The Cayley Unitary Quotient construction uses the mul star self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CayleyIndependent.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CayleyIndependent.lean#L14-L16

import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_52.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndepA
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CayleyIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CayleyUnitaryQuotient
variable {n : ℕ}

theorem GlobalTheory.CayleyUnitaryQuotient.mul_star_self {P : Matrix (Fin n) (Fin n) ℂ} (hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    P * Pᴴ = 1 := by sorry
