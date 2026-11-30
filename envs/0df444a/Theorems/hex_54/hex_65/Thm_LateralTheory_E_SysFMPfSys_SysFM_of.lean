-- Prove2me | Theorems.hex_54.hex_65.Thm_LateralTheory_E_SysFMPfSys_SysFM_of
-- name    : LateralTheory.E.SysFMPfSys.SysFM_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:55.901682+00:00
-- url     : https://prove2.me/theorems/5465becf-a627-58a6-b8de-23f752f1904e
-- title:
--   Sys FMPf Sys: Sys FM of
-- statement:
--   The Sys FMPf Sys construction uses the Sys FM of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfSys.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfSys.lean#L77-L78

import Definitions.hex_0e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfAlg
import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Theorems.hex_6a.hex_fb.Thm_LateralTheory_E_SysFMPf_SysFM_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.SysFMPfAlg
open LateralTheory LateralTheory.E LateralTheory.E.SysFMPfSys

theorem LateralTheory.E.SysFMPfSys.SysFM_of (hI : IdemSec) (hE : FMex) (hR : FMrange) : LateralTheory.E.NbIsoPf.SysFM := by sorry
