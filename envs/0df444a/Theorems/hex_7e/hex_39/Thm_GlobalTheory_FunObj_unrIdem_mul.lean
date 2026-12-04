-- Prove2me | Theorems.hex_7e.hex_39.Thm_GlobalTheory_FunObj_unrIdem_mul
-- name    : GlobalTheory.FunObj.unrIdem_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:00:33.581645+00:00
-- url     : https://prove2.me/theorems/7e39c8f1-0938-506e-a595-85f8f9ee9086
-- title:
--   Fun Obj: unr Idem mul
-- statement:
--   The Fun Obj construction uses the unr Idem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefNodeIsV.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefNodeIsV.lean#L32-L34

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_80.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePrimeSetAvoidingGridPlacesStatement
import Definitions.hex_12.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterUnramifiedOffFinitePrimesStatement
import Definitions.hex_60.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalBasisSplitSupportedAdelicPointStatement
import Definitions.hex_08.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLatticeStatement
import Definitions.hex_6f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefNodeIsV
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FunObj

theorem GlobalTheory.FunObj.unrIdem_mul {D : D7} {a b : (AE D)ˣ →* Circle} {e : AE D} (ha : UnrIdem a e) (hb : UnrIdem b e) :
    UnrIdem (a * b) e := by sorry
