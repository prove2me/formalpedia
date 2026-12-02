-- Prove2me | Theorems.hex_78.hex_86.Thm_LateralTheory_E_SHLocPf_SHLoc_of
-- name    : LateralTheory.E.SHLocPf.SHLoc_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:24.032161+00:00
-- url     : https://prove2.me/theorems/7886d403-09df-5b97-818c-9baa4852b689
-- title:
--   SHLoc Pf: SHLoc of
-- statement:
--   The SHLoc Pf construction uses the SHLoc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHLocPf.lean#L94-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHLocPf.lean#L94-L131

import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_24.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_SHLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.SHLocPf

theorem LateralTheory.E.SHLocPf.SHLoc_of (hB : Build) (hL : Lift) : LateralTheory.E.SHExistsPf.SHLoc := by sorry
