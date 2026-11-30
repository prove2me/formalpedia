-- Prove2me | Theorems.hex_cc.hex_2c.Thm_LateralTheory_E_t_D3Cut_homD_of
-- name    : LateralTheory.E.t_D3Cut.homD_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:47:57.094305+00:00
-- url     : https://prove2.me/theorems/cc2cc4ac-03e1-479e-aa5b-a1e3261c5c9c
-- title:
--   t D3 Cut: hom D of
-- statement:
--   The t D3 Cut construction uses the hom D of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ValSuccAbove.lean#L12-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ValSuccAbove.lean#L12-L44

import Definitions.hex_03.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleGroupHomologySlantOfDeltaCochain
import Definitions.hex_71.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_ValSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_D3Cut

theorem LateralTheory.E.t_D3Cut.homD_of (h : Faces) : HomD := by sorry
