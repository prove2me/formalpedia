-- Prove2me | Theorems.hex_82.hex_b3.Thm_GlobalTheory_WeilConjAdjoint_conjAdjoint_cj
-- name    : GlobalTheory.WeilConjAdjoint.conjAdjoint_cj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:43:24.387521+00:00
-- url     : https://prove2.me/theorems/82b3e1a0-85cf-5373-9e97-fdc7f4d08967
-- title:
--   Weil Conj Adjoint: conj Adjoint cj
-- statement:
--   The Weil Conj Adjoint construction uses the conj Adjoint cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilConjugationAdjointRuleStandardChar.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilConjugationAdjointRuleStandardChar.lean#L35-L37

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConjugateAdjointDagger
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_62.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpaceStatement
import Definitions.hex_a1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpacesStatement
import Definitions.hex_da.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointSymplecticActionThetaHeisenbergStatement
import Definitions.hex_b4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPairStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilConjugationAdjointRuleStandardChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.WeilConjAdjoint
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.ChiGrid
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.WeilConjAdjoint.conjAdjoint_cj (om : Rep S T) (g : GA D S) (h : GA D T) (f : WO S T → ℂ) :
    conjAdjoint om (h, g) (cj (dagger T S) f) = cj (dagger T S) (om (g, h) f) := by sorry
