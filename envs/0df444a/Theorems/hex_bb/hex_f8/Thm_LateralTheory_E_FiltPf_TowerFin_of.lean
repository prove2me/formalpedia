-- Prove2me | Theorems.hex_bb.hex_f8.Thm_LateralTheory_E_FiltPf_TowerFin_of
-- name    : LateralTheory.E.FiltPf.TowerFin_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:56:05.22152+00:00
-- url     : https://prove2.me/theorems/bbf8847e-3907-51d0-bb51-75900b0991c9
-- title:
--   Filt Pf: Tower Fin of
-- statement:
--   The Filt Pf construction uses the Tower Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L203-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L203-L205

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf

theorem LateralTheory.E.FiltPf.TowerFin_of : LateralTheory.E.FiltPf.TowerFin := by sorry
