-- Prove2me | Theorems.hex_52.hex_80.Thm_LateralTheory_EtaleTrace_base_gives_h0_locally_constant
-- name    : LateralTheory.EtaleTrace.base_gives_h0_locally_constant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:31:56.078687+00:00
-- url     : https://prove2.me/theorems/528070e8-67ad-546e-8a4f-d745cc5d6ce5
-- title:
--   Etale Trace: base gives h0 locally constant
-- statement:
--   The Etale Trace construction uses the base gives h0 locally constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/EtaleTateTwistSectionsDeterminedByPointsOfProper.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/EtaleTateTwistSectionsDeterminedByPointsOfProper.lean#L17-L17

import Definitions.hex_ea.hex_91.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointAndSections
import Definitions.hex_a6.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionsDeterminedByPointsOfProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.base_gives_h0_locally_constant (hB : Base) : A9 := by sorry
