-- Prove2me | Theorems.hex_d1.hex_4b.Thm_GlobalTheory_CompanionTheory_ThetaOrbit_bijective_mul_rowBasis
-- name    : GlobalTheory.CompanionTheory.ThetaOrbit.bijective_mul_rowBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:06:48.203695+00:00
-- url     : https://prove2.me/theorems/d14b3b36-d3df-5afc-9a85-871b40252fb6
-- title:
--   Theta Orbit: bijective mul row Basis
-- statement:
--   The Theta Orbit construction uses the bijective mul row Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOfTsumEnormLtTop.lean#L98-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOfTsumEnormLtTop.lean#L98-L144

import Mathlib
import Definitions.hex_95.hex_3f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_ThetaOrbits
import Definitions.hex_83.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeVecMulLinearEq
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_37.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsoluteThetaIntegralLeContinuousSeminorm
import Definitions.hex_13.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOfTsumEnormLtTop
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaOrbit
variable {K : Type} [Field K]
open GlobalTheory.CompanionTheory.MatrixRowSpace

theorem GlobalTheory.CompanionTheory.ThetaOrbit.bijective_mul_rowBasis (m n : ℕ)
    (c : ∀ U : Submodule K (Fin n → K), Matrix (Fin (Module.finrank K U)) (Fin n) K)
    (hc : ∀ U, LinearIndependent K (c U) ∧ Submodule.span K (Set.range (c U)) = U) :
    Function.Bijective (fun q : (Σ U : Submodule K (Fin n → K),
      {x : Matrix (Fin m) (Fin (Module.finrank K U)) K // x.rank = Module.finrank K U}) => q.2.1 * c q.1) := by sorry
