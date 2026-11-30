-- Prove2me | Theorems.hex_72.hex_b9.Thm_LateralTheory_E_HZeroPf_HZero_of
-- name    : LateralTheory.E.HZeroPf.HZero_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:37.567784+00:00
-- url     : https://prove2.me/theorems/72b945a9-c687-5de1-978d-d4bce653accd
-- title:
--   HZero Pf: HZero of
-- statement:
--   The HZero Pf construction uses the HZero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HZeroPf.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HZeroPf.lean#L19-L30

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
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
open LateralTheory LateralTheory.E LateralTheory.E.HZeroPf
open LateralTheory.E.t_E2Cut

theorem LateralTheory.E.HZeroPf.HZero_of (hR : RootAIC) (hB : ResBij) : LateralTheory.E.t_E2Cut.HZero := by sorry
