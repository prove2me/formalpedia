-- Prove2me | Theorems.hex_8f.hex_02.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_psh_limit_ext
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.psh_limit_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:37.0264+00:00
-- url     : https://prove2.me/theorems/8f02d9c2-8038-5d8e-8e29-17686e5248c3
-- title:
--   Chart: psh limit ext
-- statement:
--   The Chart construction uses the psh limit ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWCechRec.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWCechRec.lean#L8-L17

import Definitions.hex_bc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.psh_limit_ext {J : Type} [SmallCategory J] (F : J ⥤ PSh) (U : Scheme.{0}ᵒᵖ) (w w' : (limit F).obj U)
    (h : ∀ j, (limit.π F j).app U w = (limit.π F j).app U w') : w = w' := by sorry
