-- Prove2me | Theorems.hex_67.hex_8b.Thm_GlobalTheory_HeckeVacuum_act_mul
-- name    : GlobalTheory.HeckeVacuum.act_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:18:18.964201+00:00
-- url     : https://prove2.me/theorems/678ba749-c385-5202-8313-56508ecc530b
-- title:
--   Hecke Vacuum: act mul
-- statement:
--   The Hecke Vacuum construction uses the act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqrtDivMulEqSqrtMul.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqrtDivMulEqSqrtMul.lean#L78-L79

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
import Definitions.hex_e1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksProperties
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Theorems.hex_23.hex_68.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_mul
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_RatAut_act_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.HeckeVacuum.act_mul (h h' : GA D T) (u : WO S T) : actO S T 1 (h * h') u = actO S T 1 h (actO S T 1 h' u) := by sorry
