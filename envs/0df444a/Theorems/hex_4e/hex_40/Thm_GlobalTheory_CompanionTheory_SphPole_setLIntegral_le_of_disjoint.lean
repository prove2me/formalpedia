-- Prove2me | Theorems.hex_4e.hex_40.Thm_GlobalTheory_CompanionTheory_SphPole_setLIntegral_le_of_disjoint
-- name    : GlobalTheory.CompanionTheory.SphPole.setLIntegral_le_of_disjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:10:55.462616+00:00
-- url     : https://prove2.me/theorems/4e40c3ab-a580-515f-8cea-b822b5a54874
-- title:
--   Sph Pole: set LIntegral le of disjoint
-- statement:
--   The Sph Pole construction uses the set LIntegral le of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalBoundOfHeights.lean#L32-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalBoundOfHeights.lean#L32-L57

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_54.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GodementSummableHeightRpowRepresentativesStatement
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_af.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemDoublingSiegelParabolicIffChartMemSiegelUnnStatement
import Definitions.hex_17.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartSiegelLeviDetEqStatement
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledSpaceMaximalLevelLatticeStatement
import Definitions.hex_a1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactLevelHeightScalesIsotropicFrameStatement
import Definitions.hex_de.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameRankLeAndExistsRationalSwapStatement
import Definitions.hex_9f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureHeightShellLeIsotropicFrameQuotientStatement
import Definitions.hex_a0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicEisensteinSeriesRationalPointsPermuteTeStatement
import Definitions.hex_fd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLintegralRpowLeOfShellBoundStatement
import Definitions.hex_08.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetLIntegralTsumUnfoldOfCosetRepresentativesStatement
import Definitions.hex_90.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__LeftInvOfIsSection_df7d465536a8a8e8
import Definitions.hex_d2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledSpaceMaximalLevelLattice
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Definitions.hex_71.hex_d2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelSectionLeviMulEqAbsDetPow_457a9cbf5f122710
import Definitions.hex_10.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittDecompositionIsotropicFrameEisensteinDictionStatement
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerInductionLaw
import Definitions.hex_8b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledBasisSkewColumnMatrixGramInverseStatement
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSiegelParabolicConjDoubledCompact
import Definitions.hex_6c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalBoundOfHeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal TensorProduct Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphPole

theorem GlobalTheory.CompanionTheory.SphPole.setLIntegral_le_of_disjoint {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] (μ : Measure G) [μ.IsMulLeftInvariant] (Γ : Subgroup G) [Countable Γ] (𝓕 U : Set G)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (hU : MeasurableSet U) (hd : ∀ γ ∈ Γ, ∀ x ∈ U, γ * x ∈ U → γ = 1)
    (f : G → ℝ≥0∞) (hinv : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) : ∫⁻ g in U, f g ∂μ ≤ ∫⁻ g in 𝓕, f g ∂μ := by sorry
