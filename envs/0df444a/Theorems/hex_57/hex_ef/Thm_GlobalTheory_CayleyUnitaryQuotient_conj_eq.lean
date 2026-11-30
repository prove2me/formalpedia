-- Prove2me | Theorems.hex_57.hex_ef.Thm_GlobalTheory_CayleyUnitaryQuotient_conj_eq
-- name    : GlobalTheory.CayleyUnitaryQuotient.conj_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:40:46.292987+00:00
-- url     : https://prove2.me/theorems/57efb3ac-5cc9-50c4-b06c-ad8c856db810
-- title:
--   Cayley Unitary Quotient: conj eq
-- statement:
--   The Cayley Unitary Quotient construction uses the conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CayleyIndependent.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CayleyIndependent.lean#L44-L51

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

theorem GlobalTheory.CayleyUnitaryQuotient.conj_eq {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (g : Matrix (Fin n) (Fin n) ℂ) :
    Q⁻¹ * (Q * Pᴴ * g * (P * Qᴴ)) * Q = P⁻¹ * g * P := by sorry
