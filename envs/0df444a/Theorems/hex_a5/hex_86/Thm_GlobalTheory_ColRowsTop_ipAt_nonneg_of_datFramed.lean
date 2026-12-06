-- Prove2me | Theorems.hex_a5.hex_86.Thm_GlobalTheory_ColRowsTop_ipAt_nonneg_of_datFramed
-- name    : GlobalTheory.ColRowsTop.ipAt_nonneg_of_datFramed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:01:03.269063+00:00
-- url     : https://prove2.me/theorems/a586dbbf-6cdc-5eed-8c9b-12a22fe23ad8
-- title:
--   Col Rows Top: ip At nonneg of dat Framed
-- statement:
--   The Col Rows Top construction uses the ip At nonneg of dat Framed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IpAtNonnegOfDatFramed.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IpAtNonnegOfDatFramed.lean#L102-L107

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerChainMatricesWithNormBoundsStatement
import Definitions.hex_d6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvFrameOfPosDef
import Definitions.hex_6c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamFramedOfPos
import Definitions.hex_ef.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatFramedOfGramPosDef
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColsInIsometry
import Definitions.hex_63.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHtNumsOfKerSideLastSide
import Definitions.hex_50.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeWordLocalConstantsStatement
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapNorm
import Definitions.hex_29.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBound
import Definitions.hex_f7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodBoundLastLog
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_95.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBoundStatement
import Definitions.hex_c5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IpAtNonnegOfDatFramed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ColRowsTop

theorem GlobalTheory.ColRowsTop.ipAt_nonneg_of_datFramed {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {h : S.Ok} (hS : DatFramed S h)
    (v : InfinitePlace K) (ψ : S.EqFun) : 0 ≤ (S.ipAt h v ψ ψ).re := by sorry
