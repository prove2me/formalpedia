-- Prove2me | Theorems.hex_d2.hex_b3.Thm_GlobalTheory_BrNormCompare_lastMapNorm_iff_brNorm
-- name    : GlobalTheory.BrNormCompare.lastMapNorm_iff_brNorm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:00:49.831977+00:00
-- url     : https://prove2.me/theorems/d2b3c7db-ccf1-5721-a72f-412bbf05c965
-- title:
--   Br Norm Compare: last Map Norm iff br Norm
-- statement:
--   The Br Norm Compare construction uses the last Map Norm iff br Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthNormLogBoundIffOrthBound.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthNormLogBoundIffOrthBound.lean#L80-L94

import Mathlib
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledCoisometryNorms
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.BrNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.BrNormCompare.lastMapNorm_iff_brNorm : OrthogonalNormSquareSum.LastMapNorm ↔ ScaledCoisometryNorms.BrNorm := by sorry
