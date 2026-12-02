-- Prove2me | Theorems.hex_83.hex_95.Thm_LateralTheory_E_LocTensorPf_LocTensor_of
-- name    : LateralTheory.E.LocTensorPf.LocTensor_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:08.637179+00:00
-- url     : https://prove2.me/theorems/8395aff2-ac1c-5165-addd-ca80224471e7
-- title:
--   Loc Tensor Pf: Loc Tensor of
-- statement:
--   The Loc Tensor Pf construction uses the Loc Tensor of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L230-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L230-L235

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf

theorem LateralTheory.E.LocTensorPf.LocTensor_of : LateralTheory.E.SHTensorPf.LocTensor := by sorry
