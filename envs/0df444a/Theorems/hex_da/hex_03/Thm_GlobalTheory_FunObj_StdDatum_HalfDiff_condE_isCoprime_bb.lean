-- Prove2me | Theorems.hex_da.hex_03.Thm_GlobalTheory_FunObj_StdDatum_HalfDiff_condE_isCoprime_bb
-- name    : GlobalTheory.FunObj.StdDatum.HalfDiff.condE_isCoprime_bb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:08:51.348392+00:00
-- url     : https://prove2.me/theorems/da03db77-cc92-5a4e-8523-9a8967dca859
-- title:
--   Half Diff: cond E is Coprime bb
-- statement:
--   The Half Diff construction uses the cond E is Coprime bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridConductorIdealCMIsCoprimeHalfDifferent.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridConductorIdealCMIsCoprimeHalfDifferent.lean#L14-L16

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_dc.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondEIsCoprimeHalfDifferent
import Definitions.hex_ad.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridConductorIdealCMIsCoprimeHalfDifferent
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
open GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.StdDatum GlobalTheory.FunObj.StdDatum.HalfDiff

theorem GlobalTheory.FunObj.StdDatum.HalfDiff.condE_isCoprime_bb {D : D7} {T : Type} {L : LevCh D T} (P : Places L) (h1 : Nat.Coprime D.host.pde (D.host.QS * D.host.q))
    (h2 : Nat.Coprime D.host.pde' (D.host.QS * D.host.q)) : IsCoprime (condE P) D.host.𝔟 := by sorry
