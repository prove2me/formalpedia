-- Prove2me | Theorems.hex_af.hex_1e.Thm_LateralTheory_E_SteinPf_Stein_of
-- name    : LateralTheory.E.SteinPf.Stein_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:49:04.196468+00:00
-- url     : https://prove2.me/theorems/af1ea08c-145a-56c3-a471-0a5da7e93bd0
-- title:
--   Stein Pf: Stein of
-- statement:
--   The Stein Pf construction uses the Stein of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SteinPf.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SteinPf.lean#L25-L33

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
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
open LateralTheory LateralTheory.E LateralTheory.E.SteinPf
open LateralTheory.E.t_E2Cut

theorem LateralTheory.E.SteinPf.Stein_of (hR : RelNorm) (hA : AICOpen) : Stein := by sorry
