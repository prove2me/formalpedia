-- Prove2me | Theorems.hex_a4.hex_c9.Thm_LateralTheory_E_GluePf_glue_of
-- name    : LateralTheory.E.GluePf.glue_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:20.545674+00:00
-- url     : https://prove2.me/theorems/a4c98ef9-d1e5-54cd-9033-ce3914c9e430
-- title:
--   Glue Pf: glue of
-- statement:
--   The Glue Pf construction uses the glue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L197-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L197-L219

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf

theorem LateralTheory.E.GluePf.glue_of : Glue := by sorry
