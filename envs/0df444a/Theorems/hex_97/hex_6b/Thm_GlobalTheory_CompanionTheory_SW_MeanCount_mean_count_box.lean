-- Prove2me | Theorems.hex_97.hex_6b.Thm_GlobalTheory_CompanionTheory_SW_MeanCount_mean_count_box
-- name    : GlobalTheory.CompanionTheory.SW.MeanCount.mean_count_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T14:56:47.656637+00:00
-- url     : https://prove2.me/theorems/976b0941-30ca-59e4-835c-57f6b508e203
-- title:
--   Mean Count: mean count box
-- statement:
--   The Mean Count construction uses the mean count box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaMeasureNonzeroVectorsBound.lean#L36-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaMeasureNonzeroVectorsBound.lean#L36-L127

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_10.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainExistsUnitaryStatement
import Definitions.hex_7e.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaustStatement
import Definitions.hex_d5.hex_4a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RationalGramAdelicCompactFiniteStatement
import Definitions.hex_b8.hex_23.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SmallBoxGramScalarZeroStatement
import Definitions.hex_48.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CountingRationalVectorsBoxBoundStatement
import Definitions.hex_a2.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CountingVectorsBoundedLargeRadiusStatement
import Definitions.hex_17.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaMeasureIntegralFormulaStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_d2.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaMeasureNonzeroVectorsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.MeanCount

theorem GlobalTheory.CompanionTheory.SW.MeanCount.mean_count_box : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 3 ≤ M → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J)), IsHaarH F E σ M J μ → IsFDH F E σ M J μ 𝓕 → ∀ N : ℕ, 0 < N → ∃ C : ℝ, ∀ r : ℝ, 0 < r → thetaMeas σ J μ 𝓕 {X : Fin 1 → Fin M → E | X ≠ 0} {X | (∀ v, (fun a i => (N : Fv F v ⊗[F] E) * projV v (projFin X) a i) ∈ latV b v) ∧ sizeTup b (projInf X) ≤ r} ≤ ENNReal.ofReal (C * (r ^ (Module.finrank ℚ F * M) + r ^ (2 * Module.finrank ℚ F * M))) := by sorry
