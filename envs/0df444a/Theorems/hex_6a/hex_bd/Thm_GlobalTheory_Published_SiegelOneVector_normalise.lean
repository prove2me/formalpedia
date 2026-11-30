-- Prove2me | Theorems.hex_6a.hex_bd.Thm_GlobalTheory_Published_SiegelOneVector_normalise
-- name    : GlobalTheory.Published.SiegelOneVector.normalise
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:25:31.37602+00:00
-- url     : https://prove2.me/theorems/6abd8978-ae14-5eec-9faf-b8c5d83bb61e
-- title:
--   Siegel One Vector: normalise
-- statement:
--   The Siegel One Vector construction uses the normalise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/IsSchwartzBruhatOfProd.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/IsSchwartzBruhatOfProd.lean#L92-L100

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_92.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTR
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_d6.hex_e0.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_IsSchwartzBruhatOfProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelOneVector
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem GlobalTheory.Published.SiegelOneVector.normalise (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (μ : Measure (HA (AF F) σ J))
    (𝓕 : Set (HA (AF F) σ J)) (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (HFinIn (AF F) σ J) 𝓕 μ) :
    μ 𝓕 ≠ 0 ∧ μ 𝓕 ≠ ⊤ ∧ ((μ 𝓕)⁻¹ • μ).IsHaarMeasure ∧
      IsFundamentalDomain (HFinIn (AF F) σ J) 𝓕 ((μ 𝓕)⁻¹ • μ) ∧ ((μ 𝓕)⁻¹ • μ) 𝓕 = 1 := by sorry
