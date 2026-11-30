-- Prove2me | Theorems.hex_d3.hex_0a.Thm_LateralTheory_E_ChernClassExistence_cx_ext_pf
-- name    : LateralTheory.E.ChernClassExistence.cx_ext_pf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:26.386062+00:00
-- url     : https://prove2.me/theorems/d30a03e0-e581-5ab3-be13-82ed044ac7ec
-- title:
--   Chern Class Existence: cx ext pf
-- statement:
--   The Chern Class Existence construction uses the cx ext pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassExistence.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassExistence.lean#L41-L46

import Definitions.hex_22.hex_88.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
import Definitions.hex_90.hex_21.Def_Development_EtaleCohomology_TateTwists_EtaleFirstChernCochainCoboundaryVanishesSimplexD
import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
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
open LateralTheory LateralTheory.E LateralTheory.E.ChernClassExistence

theorem LateralTheory.E.ChernClassExistence.cx_ext_pf : LateralTheory.EtaleFoundations.cx_ext := by sorry
