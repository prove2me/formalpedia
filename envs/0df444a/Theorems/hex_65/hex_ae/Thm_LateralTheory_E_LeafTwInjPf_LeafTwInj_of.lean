-- Prove2me | Theorems.hex_65.hex_ae.Thm_LateralTheory_E_LeafTwInjPf_LeafTwInj_of
-- name    : LateralTheory.E.LeafTwInjPf.LeafTwInj_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:19.666765+00:00
-- url     : https://prove2.me/theorems/65ae9ca2-8f89-5c3e-813e-253946faf45f
-- title:
--   Leaf Tw Inj Pf: Leaf Tw Inj of
-- statement:
--   The Leaf Tw Inj Pf construction uses the Leaf Tw Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwInjPf.lean#L76-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwInjPf.lean#L76-L94

import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
import Definitions.hex_76.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.LeafTwSecPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwInjPf

theorem LateralTheory.E.LeafTwInjPf.LeafTwInj_of : LeafTwInj := by sorry
