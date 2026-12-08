-- Prove2me | Theorems.hex_c7.hex_88.Thm_GlobalTheory_CompanionTheory_FourierN_ker_of_rat
-- name    : GlobalTheory.CompanionTheory.FourierN.ker_of_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:23:41.685581+00:00
-- url     : https://prove2.me/theorems/c78854e6-9ae6-5a04-82b3-b834d5e159a5
-- title:
--   Fourier N: ker of rat
-- statement:
--   The Fourier N construction uses the ker of rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierZeroHolds.lean#L136-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierZeroHolds.lean#L136-L148

import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_c9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalAdelicMatricesSelfAnnihilator
import Definitions.hex_62.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteAnnihilatorOpenSubgroupInBox
import Definitions.hex_8a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousTraceMul
import Definitions.hex_c0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionIsotropicRestrictionNeZero
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfCoefficientsSeparatingCharactersEqZero
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierN
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.FourierN.ker_of_rat {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) (x : hermA D n)
    (hx : x ∈ ratHerm D n) (a : Matrix (Fin n) (Fin n) D.host.E) : ψ (-pr a x.1) = 1 := by sorry
