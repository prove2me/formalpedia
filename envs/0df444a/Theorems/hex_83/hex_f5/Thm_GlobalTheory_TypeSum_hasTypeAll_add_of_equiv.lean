-- Prove2me | Theorems.hex_83.hex_f5.Thm_GlobalTheory_TypeSum_hasTypeAll_add_of_equiv
-- name    : GlobalTheory.TypeSum.hasTypeAll_add_of_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:52:15.372488+00:00
-- url     : https://prove2.me/theorems/83f5791d-093f-55f3-ab7e-4ad4bda9d590
-- title:
--   Type Sum: has Type All add of equiv
-- statement:
--   The Type Sum construction uses the has Type All add of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasTypeAllAddOfEquiv.lean#L202-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasTypeAllAddOfEquiv.lean#L202-L244

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_82.hex_e1.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsTypeAtCentral
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_86.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeTransport
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TypeSum
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace Topology
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.TypeSum.hasTypeAll_add_of_equiv {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {σ' : Mx n → (H' →L[ℂ] H')} {ε : Fin n → Bool} (hσ : IsURepOn (UJset ε) σ)
    (U : H' ≃ₗᵢ[ℂ] H) (hU : ∀ g ∈ UJset ε, ∀ v, U (σ' g v) = σ g (U v)) {P P' G : Mx n} (hP : IsUnit P)
    (hP' : IsUnit P') (hG : Pᴴ * Jm ε * P = G) (hG' : P'ᴴ * Jm ε * P' = G) {f f' : Mx n → ℂ}
    (h : HasTypeAll (lieOf G) (Formalism.QuantumDeterminants.UH G) (fun g => σ (P * g * P⁻¹)) f)
    (h' : HasTypeAll (lieOf G) (Formalism.QuantumDeterminants.UH G) (fun g => σ' (P' * g * P'⁻¹)) f') :
    HasTypeAll (lieOf G) (Formalism.QuantumDeterminants.UH G) (fun g => σ (P * g * P⁻¹)) fun g => f g + f' g := by sorry
