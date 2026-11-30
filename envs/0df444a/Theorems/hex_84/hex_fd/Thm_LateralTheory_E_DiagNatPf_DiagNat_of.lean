-- Prove2me | Theorems.hex_84.hex_fd.Thm_LateralTheory_E_DiagNatPf_DiagNat_of
-- name    : LateralTheory.E.DiagNatPf.DiagNat_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:23.465225+00:00
-- url     : https://prove2.me/theorems/84fdf54c-e06c-52ef-a25a-374e547323ea
-- title:
--   Diag Nat Pf: Diag Nat of
-- statement:
--   The Diag Nat Pf construction uses the Diag Nat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagNatPf.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagNatPf.lean#L6-L12

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_01.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_DiagNatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.DiagNatPf
open LateralTheory.E.PartDiagCut

theorem LateralTheory.E.DiagNatPf.DiagNat_of : LateralTheory.E.PartDiagCut.DiagNat := by sorry
