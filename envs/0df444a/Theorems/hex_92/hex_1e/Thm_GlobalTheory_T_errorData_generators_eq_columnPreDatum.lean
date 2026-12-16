-- Prove2me | Theorems.hex_92.hex_1e.Thm_GlobalTheory_T_errorData_generators_eq_columnPreDatum
-- name    : GlobalTheory.T.errorData_generators_eq_columnPreDatum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:55:36.161485+00:00
-- url     : https://prove2.me/theorems/921e0afc-6b19-5c87-af26-e43e086d2714
-- title:
--   T: error Data generators eq column Pre Datum
-- statement:
--   The T construction uses the error Data generators eq column Pre Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ErrorDataGeneratorsEqColumnPreDatumStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ErrorDataGeneratorsEqColumnPreDatumStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ErrorDataGeneratorsEqColumnPreDatum
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_e5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ErrorDataGeneratorsEqColumnPreDatumStatement
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full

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

theorem GlobalTheory.T.errorData_generators_eq_columnPreDatum : ∀ (B : GlobalTheory.Mem.Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (t : ColT w Z), (Formalism.L2.Herm.toErrXS t.full.1).piG = w.px.piG ∧ (Formalism.L2.Herm.toErrXS t.full.1).piT = w.px.piT := by sorry
