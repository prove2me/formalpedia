-- Prove2me | Theorems.hex_6e.hex_c6.Thm_GlobalTheory_CompanionTheory_Mass_One_theta_locFin
-- name    : GlobalTheory.CompanionTheory.Mass.One.theta_locFin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:11:25.009248+00:00
-- url     : https://prove2.me/theorems/6ec60398-b5e6-56b0-bc3a-df82f1d4bb43
-- title:
--   One: theta loc Fin
-- statement:
--   The One construction uses the theta loc Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VectorLengthFormulaOfParts.lean#L37-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VectorLengthFormulaOfParts.lean#L37-L99

import Mathlib
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_c3.hex_4d.Def_Development_WeilBound_CoreStatements_ThetaDilations_ThetaLint
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_9c.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SummableOneDivAbsNormSq
import Definitions.hex_32.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlacesStatement
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_3e.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorLengthFormulaOfParts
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mass GlobalTheory.CompanionTheory.Mass.One
open PositivityTheory.Rg.Mass

theorem GlobalTheory.CompanionTheory.Mass.One.theta_locFin {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J)
    (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J)) (hμ : IsHaarH F E σ M J μ) (h𝓕 : IsFDH F E σ M J μ 𝓕)
    (C : Set (HA (AF F) σ J)) (hC : IsCompact C) (hcov : ∀ h, ∃ γ : HFinIn (AF F) σ J, ∃ c ∈ C, h = γ • c)
    (hμ0 : μ 𝓕 ≠ 0) (hμt : μ 𝓕 ≠ ⊤) (n : ℕ) (S : Set (Fin n → Fin M → E)) :
    IsLocallyFiniteMeasure (thetaMeas σ J μ 𝓕 S) := by sorry
