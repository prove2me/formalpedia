-- Prove2me | Theorems.hex_c7.hex_8b.Thm_GlobalTheory_FunObj_StdDatum_TwBig_modT_isCoprime_bb
-- name    : GlobalTheory.FunObj.StdDatum.TwBig.modT_isCoprime_bb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:16:40.408484+00:00
-- url     : https://prove2.me/theorems/c78b0c79-0a18-57f5-8777-f49f418a92b6
-- title:
--   Tw Big: mod T is Coprime bb
-- statement:
--   The Tw Big construction uses the mod T is Coprime bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBottomPairBigMemberTwistedTuple.lean#L198-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBottomPairBigMemberTwistedTuple.lean#L198-L204

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_bd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqMulGaussianLatticeTranslateEqShifted
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
import Definitions.hex_b5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPrincipalCongruenceLevelSubgroupIffIntegralCo
import Definitions.hex_ce.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongLevRelIndexLe
import Definitions.hex_64.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBlockCongruenceLevelSubgroupIffStabilizerEntr
import Definitions.hex_e9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetLeftTransversalOfRelIndexNeZero
import Definitions.hex_4a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTransversalLeftTranslateInvariant
import Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetThetaVectorMemThetaFunctions
import Definitions.hex_0e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilFixesCosetVectorCongruentOneModIdealStatement
import Definitions.hex_73.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaDatumEigenvectorBlockLevelStatement
import Definitions.hex_81.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaDatumPresentationLevelNormStatement
import Definitions.hex_16.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormEqUnderOfIdemAt
import Definitions.hex_91.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeUNuInvEqOneOfCong
import Definitions.hex_a7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModTSupConj
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulLeOfIsConjPl
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_af.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridConductorIdealCMIsCoprimeHalfDifferentStatement
import Definitions.hex_3c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairBigMemberTwistedTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.StdDatum GlobalTheory.FunObj.StdDatum.TwBig

theorem GlobalTheory.FunObj.StdDatum.TwBig.modT_isCoprime_bb {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T} (hL : L.Is μ₀) (G : GridData L sc) (t : T)
    (hb : IsCoprime (condE G.pl) D.host.𝔟) : IsCoprime (modT G t) D.host.𝔟 := by sorry
