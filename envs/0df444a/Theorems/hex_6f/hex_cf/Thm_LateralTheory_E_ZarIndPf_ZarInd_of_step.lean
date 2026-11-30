-- Prove2me | Theorems.hex_6f.hex_cf.Thm_LateralTheory_E_ZarIndPf_ZarInd_of_step
-- name    : LateralTheory.E.ZarIndPf.ZarInd_of_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:29.90528+00:00
-- url     : https://prove2.me/theorems/6fcfde2f-8702-5ffa-b5dd-9a61aff1d1e9
-- title:
--   Zar Ind Pf: Zar Ind of step
-- statement:
--   The Zar Ind Pf construction uses the Zar Ind of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean#L65-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean#L65-L77

import Definitions.hex_20.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkGerm
import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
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
open LateralTheory LateralTheory.E LateralTheory.E.ZarIndPf

theorem LateralTheory.E.ZarIndPf.ZarInd_of_step (hS : Step) : ZarInd := by sorry
