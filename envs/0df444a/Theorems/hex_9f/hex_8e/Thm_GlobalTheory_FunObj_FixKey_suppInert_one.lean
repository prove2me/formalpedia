-- Prove2me | Theorems.hex_9f.hex_8e.Thm_GlobalTheory_FunObj_FixKey_suppInert_one
-- name    : GlobalTheory.FunObj.FixKey.suppInert_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:37:43.16053+00:00
-- url     : https://prove2.me/theorems/9f8ea2cc-56a1-5543-a74d-9d8bfbb3e316
-- title:
--   Fix Key: supp Inert one
-- statement:
--   The Fix Key construction uses the supp Inert one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilFixesCosetVectorCongruentOneModIdeal.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilFixesCosetVectorCongruentOneModIdeal.lean#L37-L38

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Definitions.hex_0e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitInertFactorizationUnitaryLatticeStabiStatement
import Definitions.hex_9c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruentOneDetSubOneMemIdealMulConjStatement
import Definitions.hex_7a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewLStatement
import Definitions.hex_6a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealMatrixApproxCongruentOneTranslateStatement
import Definitions.hex_af.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPointMemStandardAndSkewLatticeOfEntriesMemStatement
import Definitions.hex_00.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerStandardToSkewMemThetaSpaceStatement
import Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilFixesCosetVectorCongruentOneModIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.FixKey

theorem GlobalTheory.FunObj.FixKey.suppInert_one (D : D7) (N : ℕ) : SuppInert D ((1 : GA D N) : GL (Fin N) (AE D)) := by sorry
