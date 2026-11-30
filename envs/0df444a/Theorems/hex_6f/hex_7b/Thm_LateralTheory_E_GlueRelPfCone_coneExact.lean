-- Prove2me | Theorems.hex_6f.hex_7b.Thm_LateralTheory_E_GlueRelPfCone_coneExact
-- name    : LateralTheory.E.GlueRelPfCone.coneExact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:28.469036+00:00
-- url     : https://prove2.me/theorems/6f7bc64f-9297-51c2-90c8-cb8018b7edad
-- title:
--   Glue Rel Pf Cone: cone Exact
-- statement:
--   The Glue Rel Pf Cone construction uses the cone Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfCone.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfCone.lean#L44-L46

import Definitions.hex_ae.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPf
import Definitions.hex_78.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex CochainComplex
open LateralTheory LateralTheory.E LateralTheory.E.GlueRelPfCone

theorem LateralTheory.E.GlueRelPfCone.coneExact : LateralTheory.E.GlueRelPf.ConeExact := by sorry
