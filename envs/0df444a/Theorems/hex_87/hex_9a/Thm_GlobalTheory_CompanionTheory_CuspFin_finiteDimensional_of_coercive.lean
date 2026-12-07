-- Prove2me | Theorems.hex_87.hex_9a.Thm_GlobalTheory_CompanionTheory_CuspFin_finiteDimensional_of_coercive
-- name    : GlobalTheory.CompanionTheory.CuspFin.finiteDimensional_of_coercive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:59.098195+00:00
-- url     : https://prove2.me/theorems/879acb96-e3e6-57fe-9d23-a3069cfb1a34
-- title:
--   Cusp Fin: finite Dimensional of coercive
-- statement:
--   The Cusp Fin construction uses the finite Dimensional of coercive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDimensionalOfEmbedding.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDimensionalOfEmbedding.lean#L57-L67

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_1a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspDiscreteDecompositionOfDecay
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_f3.hex_19.Def_Development_WeilBound_CoreStatements_MeasureExistence_ExistsMeas
import Definitions.hex_e0.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfCompactCoerciveStatement
import Definitions.hex_0b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicOpenNeighbourhoodProduct
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_OneMemOffK
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_51.hex_d3.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfVec
import Definitions.hex_b9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfOrbit
import Definitions.hex_28.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfEmbedding
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult MeasureTheory NumberField Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspFin
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.Orb GlobalTheory.AdelicU GlobalTheory.SplitWeil
variable {D : D7} {V : HSp D}

theorem GlobalTheory.CompanionTheory.CuspFin.finiteDimensional_of_coercive (hP : GlobalTheory.Published.CuspDecayBound) (μ : Measure (GA D V)) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (Sb : Submodule ℂ (L2cusp V μ)) {N : Set (GA D V)} (hN : N ∈ 𝓝 (1 : GA D V))
    (h : ∀ g ∈ N, ∀ u ∈ Sb, (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (⟪u, Rcusp V μ g u⟫_ℂ).re) : FiniteDimensional ℂ Sb := by sorry
