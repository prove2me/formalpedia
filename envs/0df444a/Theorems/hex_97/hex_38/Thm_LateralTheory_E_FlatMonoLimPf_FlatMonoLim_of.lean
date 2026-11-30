-- Prove2me | Theorems.hex_97.hex_38.Thm_LateralTheory_E_FlatMonoLimPf_FlatMonoLim_of
-- name    : LateralTheory.E.FlatMonoLimPf.FlatMonoLim_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:07:21.955848+00:00
-- url     : https://prove2.me/theorems/9738c6e2-696a-5902-b71b-2a658fe470ab
-- title:
--   Flat Mono Lim Pf: Flat Mono Lim of
-- statement:
--   The Flat Mono Lim Pf construction uses the Flat Mono Lim of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FlatMonoLimPf.lean#L18-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FlatMonoLimPf.lean#L18-L51

import Definitions.hex_c2.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_NbIsoPf
import Definitions.hex_d7.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_FlatMonoLimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.FlatMonoLimPf

theorem LateralTheory.E.FlatMonoLimPf.FlatMonoLim_of : LateralTheory.E.NbIsoPf.FlatMonoLim := by sorry
