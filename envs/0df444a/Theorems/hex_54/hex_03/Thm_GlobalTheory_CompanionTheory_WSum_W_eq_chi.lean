-- Prove2me | Theorems.hex_54.hex_03.Thm_GlobalTheory_CompanionTheory_WSum_W_eq_chi
-- name    : GlobalTheory.CompanionTheory.WSum.W_eq_chi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T15:43:48.439487+00:00
-- url     : https://prove2.me/theorems/540324d6-dd56-53f7-b93d-0b179773a693
-- title:
--   WSum: W eq chi
-- statement:
--   The WSum construction uses the W eq chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinCoefficientsSummable.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinCoefficientsSummable.lean#L53-L55

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRs
import Definitions.hex_6b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralContinuousStatement
import Definitions.hex_69.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLocallySummableBoundStatement
import Definitions.hex_c2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoissonSummationHermitianLatticeStatement
import Definitions.hex_24.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOfLatticeDecayStatement
import Definitions.hex_99.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierOneParameterIntegralStatement
import Definitions.hex_26.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierParameterDerivativeStatement
import Definitions.hex_15.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperateMultiplierPreservesSchwartzStatement
import Definitions.hex_97.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMultiplierTemperateStatement
import Definitions.hex_59.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterAlongOneParameterPathStatement
import Definitions.hex_e0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectivePairingFiniteFamilyStatement
import Definitions.hex_07.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMultiplePathTrivialCharacterStatement
import Definitions.hex_63.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSchwartzAHaarStatement
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_9f.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinCoefficientsSummable
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WSum
variable {D : D7} {r : ℕ}

theorem GlobalTheory.CompanionTheory.WSum.W_eq_chi (ψ : AddChar (AF D.host.F) ℂ) (V : HSp D) (μ : Measure (Mx D V.rank r)) (lam : Measure (hermA D r))
    (φ : Mx D V.rank r → ℂ) (β : HermE D r) :
    W ψ V μ lam φ β = ∫ b, Jt ψ V μ φ b * chi ψ β b ∂lam := by sorry
