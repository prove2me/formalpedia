-- Prove2me | Theorems.hex_b3.hex_3f.Thm_GlobalTheory_Svd_errXS_pi_of_colT
-- name    : GlobalTheory.Svd.errXS_pi_of_colT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:18:54.118585+00:00
-- url     : https://prove2.me/theorems/b33ff51f-fc71-53a7-9061-e1e974241ce5
-- title:
--   Svd: err XS pi of col T
-- statement:
--   The Svd construction uses the err XS pi of col T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ErrorDataGeneratorsEqColumnPreDatum.lean#L6-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ErrorDataGeneratorsEqColumnPreDatum.lean#L6-L16

import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ErrorDataGeneratorsEqColumnPreDatum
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
open GlobalTheory GlobalTheory.Svd

theorem GlobalTheory.Svd.errXS_pi_of_colT : ∀ (B : GlobalTheory.Mem.Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (t : ColT w Z), (Formalism.L2.Herm.toErrXS t.full.1).piG = w.px.piG ∧ (Formalism.L2.Herm.toErrXS t.full.1).piT = w.px.piT := by sorry
