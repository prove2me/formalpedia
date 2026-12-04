-- Prove2me | Theorems.hex_ac.hex_76.Thm_GlobalTheory_FunObj_defNode_isV
-- name    : GlobalTheory.FunObj.defNode_isV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:51:07.754118+00:00
-- url     : https://prove2.me/theorems/ac76b361-17ff-5be3-93e7-19406c233dac
-- title:
--   Fun Obj: def Node is V
-- statement:
--   The Fun Obj construction uses the def Node is V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefNodeIsV.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefNodeIsV.lean#L18-L30

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_80.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePrimeSetAvoidingGridPlacesStatement
import Definitions.hex_12.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterUnramifiedOffFinitePrimesStatement
import Definitions.hex_60.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalBasisSplitSupportedAdelicPointStatement
import Definitions.hex_08.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLatticeStatement
import Definitions.hex_6f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefNodeIsV
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FunObj

theorem GlobalTheory.FunObj.defNode_isV {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (μ0 : T) (hL : L.Is μ0)
    (X : Node) (hX : DefNode D.R.m X) : (G.node X).IsV (X.rank D) 0 := by sorry
