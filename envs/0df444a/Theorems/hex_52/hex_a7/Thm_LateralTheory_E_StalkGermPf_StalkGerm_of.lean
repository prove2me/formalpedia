-- Prove2me | Theorems.hex_52.hex_a7.Thm_LateralTheory_E_StalkGermPf_StalkGerm_of
-- name    : LateralTheory.E.StalkGermPf.StalkGerm_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:06.26807+00:00
-- url     : https://prove2.me/theorems/52a76f54-7d14-51ac-8944-32be99853fe2
-- title:
--   Stalk Germ Pf: Stalk Germ of
-- statement:
--   The Stalk Germ Pf construction uses the Stalk Germ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkGermPf.lean#L47-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkGermPf.lean#L47-L88

import Definitions.hex_20.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkGerm
import Definitions.hex_df.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_StalkGermPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
open LateralTheory LateralTheory.E LateralTheory.E.StalkGermPf
variable {Y X S : Scheme.{0}}

theorem LateralTheory.E.StalkGermPf.StalkGerm_of (hS : StalkCont) : StalkGerm := by sorry
