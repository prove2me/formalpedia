-- Prove2me | Theorems.hex_98.hex_0a.Thm_GlobalTheory_Svd_modelsAt_bpt
-- name    : GlobalTheory.Svd.modelsAt_bpt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:05:27.715878+00:00
-- url     : https://prove2.me/theorems/980a2a2c-c112-5540-bffb-f227f2564335
-- title:
--   Svd: models At bpt
-- statement:
--   The Svd construction uses the models At bpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TuplesHaveLocalModelsAtConstructedPointOverTrueC.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TuplesHaveLocalModelsAtConstructedPointOverTrueC.lean#L10-L19

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_8b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TuplesHaveLocalModelsOfStandardColumnObjectsStatement
import Definitions.hex_d1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TuplesLocalModelsOfOtherDivisionLatticesHeightsStatement
import Definitions.hex_ec.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TuplesHaveLocalModelsAtConstructedPointOverTrueC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Svd

theorem GlobalTheory.Svd.modelsAt_bpt : GlobalTheory.TwV.Lt.AdmAtEnt2 → GlobalTheory.TwV.Lt.CurveEx → ∀ (K : Ctx) (β : BPt K), β.Is (positionOf HasPart) → ModelsAt β.D β.O := by sorry
