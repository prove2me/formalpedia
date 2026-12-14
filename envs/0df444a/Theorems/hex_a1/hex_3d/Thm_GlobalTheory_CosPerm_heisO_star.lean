-- Prove2me | Theorems.hex_a1.hex_3d.Thm_GlobalTheory_CosPerm_heisO_star
-- name    : GlobalTheory.CosPerm.heisO_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:08:21.419879+00:00
-- url     : https://prove2.me/theorems/a13d68ae-ea4f-55b2-9664-703bffcda58a
-- title:
--   Cos Perm: heis O star
-- statement:
--   The Cos Perm construction uses the heis O star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergCommutantPermutesFirstRowCosetVectors.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergCommutantPermutesFirstRowCosetVectors.lean#L28-L34

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_75.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CosetVectorsNonzeroDepthFockVacuaStatement
import Definitions.hex_53.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateHalfCommutantActsOnCosetVectorByScalarStatement
import Definitions.hex_ea.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CommutantDepthLatticePermutesCosetVectorsStatement
import Definitions.hex_34.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOffPartVacuumCommutantActsByScalarStatement
import Definitions.hex_46.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorEigenOfThetaVectorAtPlaceStatement
import Definitions.hex_55.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormOffIdempotentPartOrthogonalHalfStatement
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_d3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCommutantPermutesFirstRowCosetVectors
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.CosPerm
variable {D : D7}

theorem GlobalTheory.CosPerm.heisO_star {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (S T : HSp D) (w : WO S T) (f : WO S T → ℂ) :
    heisO ψ S T w (star f) = star (heisO ψ (negSp S) T w f) := by sorry
