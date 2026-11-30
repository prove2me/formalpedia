-- Prove2me | Theorems.hex_89.hex_ae.Thm_LateralTheory_E_LeafTwSecPf_LeafTwSurj_of
-- name    : LateralTheory.E.LeafTwSecPf.LeafTwSurj_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:23.982136+00:00
-- url     : https://prove2.me/theorems/89aec70d-a5d5-5672-a106-d4fa905aadbc
-- title:
--   Leaf Tw Sec Pf: Leaf Tw Surj of
-- statement:
--   The Leaf Tw Sec Pf construction uses the Leaf Tw Surj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwSurjPf.lean#L70-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwSurjPf.lean#L70-L84

import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_f7.hex_71.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.LeafTwSecPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwSecPf

theorem LateralTheory.E.LeafTwSecPf.LeafTwSurj_of : LeafTwSurj := by sorry
