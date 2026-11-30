-- Prove2me | Theorems.hex_86.hex_01.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyZeroPf_eqv_of_iso
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf.eqv_of_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:40:29.668497+00:00
-- url     : https://prove2.me/theorems/86017770-89b1-5d8d-aa9c-2a151b99a1e0
-- title:
--   Htpy Zero Pf: eqv of iso
-- statement:
--   The Htpy Zero Pf construction uses the eqv of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyZeroPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyZeroPf.lean#L8-L12

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_95.hex_80.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf

theorem LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf.eqv_of_iso {R : Type} [CommRing R] {E E' : Spc} (f : E ⟶ E') [IsIso f] (F : Shv R) : Eqv R f F := by sorry
