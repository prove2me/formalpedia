-- Prove2me | Theorems.hex_af.hex_d1.Thm_GlobalTheory_Svd_modelsAt_of_part
-- name    : GlobalTheory.Svd.modelsAt_of_part
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:13:59.093619+00:00
-- url     : https://prove2.me/theorems/afd1bff0-f0ef-56d7-a6b0-f8a2a5131062
-- title:
--   Svd: models At of part
-- statement:
--   The Svd construction uses the models At of part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TuplesHaveLocalModelsOfStandardColumnObjects.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TuplesHaveLocalModelsOfStandardColumnObjects.lean#L11-L15

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_ee.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroTrivialStabilisersTrueColumns
import Definitions.hex_9d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLocalModelsOfSplitUnramifiedJointsStatement
import Definitions.hex_7a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointsAtAllStd
import Definitions.hex_04.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TuplesHaveLocalModelsOfStandardColumnObjects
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

theorem GlobalTheory.Svd.modelsAt_of_part : GlobalTheory.TwV.Lt.AdmAtEnt2 → GlobalTheory.TwV.Lt.CurveEx → ∀ (B : GlobalTheory.Mem.Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (O : Obj (w.D Z)), Part w Z (ofObj O) → ModelsAt (w.D Z) O := by sorry
