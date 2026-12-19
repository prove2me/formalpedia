-- Prove2me | Theorems.hex_ae.hex_4e.Thm_GlobalTheory_T_tuplesHaveLocalModels_at_constructedPoint_over_trueColumns
-- name    : GlobalTheory.T.tuplesHaveLocalModels_at_constructedPoint_over_trueColumns
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:14:04.30647+00:00
-- url     : https://prove2.me/theorems/ae4e2045-ac92-5c63-80af-0e1331702d30
-- title:
--   T: tuples Have Local Models at constructed Point over true Columns
-- statement:
--   The T construction uses the tuples Have Local Models at constructed Point over true Columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TuplesHaveLocalModelsAtConstructedPointOverTrueCStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TuplesHaveLocalModelsAtConstructedPointOverTrueCStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ec.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TuplesHaveLocalModelsAtConstructedPointOverTrueC
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TuplesHaveLocalModelsAtConstructedPointOverTrueCStatement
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

theorem GlobalTheory.T.tuplesHaveLocalModels_at_constructedPoint_over_trueColumns : GlobalTheory.TwV.Lt.AdmAtEnt2 → GlobalTheory.TwV.Lt.CurveEx → ∀ (K : Ctx) (β : BPt K), β.Is (positionOf HasPart) → ModelsAt β.D β.O := by sorry
