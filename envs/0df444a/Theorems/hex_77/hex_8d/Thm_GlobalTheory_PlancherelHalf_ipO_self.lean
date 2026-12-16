-- Prove2me | Theorems.hex_77.hex_8d.Thm_GlobalTheory_PlancherelHalf_ipO_self
-- name    : GlobalTheory.PlancherelHalf.ipO_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:10:16.018459+00:00
-- url     : https://prove2.me/theorems/778d9348-d4af-5f24-a0c2-74a83ae9d4f3
-- title:
--   Plancherel Half: ip O self
-- statement:
--   The Plancherel Half construction uses the ip O self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormSqProductDatumThetaConjugateHalf.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormSqProductDatumThetaConjugateHalf.lean#L32-L37

import Mathlib
import Definitions.hex_db.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePlancherelSchrodingerIntertwinerStatement
import Definitions.hex_34.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfLatticeIffFrameAdjointIsIntegralMatrixStatement
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointFrameMatrixAddIntegralReductionStatement
import Definitions.hex_6d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointFrameMatrixReductionEqZeroOffPlacesStatement
import Definitions.hex_bb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHalfLatticeAdjointFrameReductionsEqStatement
import Definitions.hex_9e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualHalfLatticeDetectingCharacterStatement
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_7f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSqProductDatumThetaConjugateHalf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_93.hex_ea.Thm_GlobalTheory_Size_ipO_self
import Theorems.hex_7a.hex_2e.Thm_GlobalTheory_ThetaPairingLaws_ipO_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
open GlobalTheory GlobalTheory.PlancherelHalf

theorem GlobalTheory.PlancherelHalf.ipO_self {D : D7} {m n : ℕ} (μ : Measure (Mx D m n)) (𝓕 : Set (Mx D m n)) (f : Mx D m n → ℂ) :
    GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.ipO μ 𝓕 f f = ((nrm2 μ 𝓕 f : ℝ) : ℂ) := by sorry
