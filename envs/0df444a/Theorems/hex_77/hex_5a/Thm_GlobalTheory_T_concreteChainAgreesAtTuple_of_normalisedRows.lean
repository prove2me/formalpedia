-- Prove2me | Theorems.hex_77.hex_5a.Thm_GlobalTheory_T_concreteChainAgreesAtTuple_of_normalisedRows
-- name    : GlobalTheory.T.concreteChainAgreesAtTuple_of_normalisedRows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:41:32.307015+00:00
-- url     : https://prove2.me/theorems/775a0640-ae76-5b0d-ba48-1e1957d62772
-- title:
--   T: concrete Chain Agrees At Tuple of normalised Rows
-- statement:
--   The T construction uses the concrete Chain Agrees At Tuple of normalised Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConcreteChainAgreesAtTupleOfNormalisedRowsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConcreteChainAgreesAtTupleOfNormalisedRowsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConcreteChainAgreesAtTupleOfNormalisedRows
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_de.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConcreteChainAgreesAtTupleOfNormalisedRowsStatement
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.concreteChainAgreesAtTuple_of_normalisedRows : ∀ (K : Ctx) (β : BPt K), β.Is (positionOf (HasPartAnd fun _ _ _ _ w Z => ∀ a, GlobalTheory.AtG.RowPin w.I w.ok w.l Z a)) → ∀ μ, GlobalTheory.AtG.TiesAt β.D β.O.ex.errX β.O.X μ := by sorry
