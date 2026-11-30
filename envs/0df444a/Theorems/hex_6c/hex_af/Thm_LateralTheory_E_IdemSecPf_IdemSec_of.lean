-- Prove2me | Theorems.hex_6c.hex_af.Thm_LateralTheory_E_IdemSecPf_IdemSec_of
-- name    : LateralTheory.E.IdemSecPf.IdemSec_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:22.997247+00:00
-- url     : https://prove2.me/theorems/6caf3960-0e7c-55a9-8250-ed140dd66e9f
-- title:
--   Idem Sec Pf: Idem Sec of
-- statement:
--   The Idem Sec Pf construction uses the Idem Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemSecPf.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemSecPf.lean#L34-L36

import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_ad.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_IdemSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.SysFMPf
open LateralTheory LateralTheory.E LateralTheory.E.IdemSecPf

theorem LateralTheory.E.IdemSecPf.IdemSec_of : LateralTheory.E.SysFMPfSys.IdemSec := by sorry
