-- Prove2me | Theorems.hex_ce.hex_cc.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyPf_span_mul
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyPf.span_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:48.988304+00:00
-- url     : https://prove2.me/theorems/cecc819a-369e-5b22-b72c-403e62186049
-- title:
--   Htpy Pf: span mul
-- statement:
--   The Htpy Pf construction uses the span mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyPf.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyPf.lean#L59-L61

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyPf

theorem LateralTheory.CohomologicalPurity.Thom.HtpyPf.span_mul {A : Type} [CommRing A] (x : A) (t : List A) :
    Ideal.span {x} * Ideal.span {a | a ∈ t} = Ideal.span {a | a ∈ t.map (x * ·)} := by sorry
