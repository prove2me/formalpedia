-- Prove2me | Theorems.hex_6d.hex_4a.Thm_LateralTheory_E_E8_ExciseCut_LeafConeZero_of
-- name    : LateralTheory.E.E8.ExciseCut.LeafConeZero_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:13.571131+00:00
-- url     : https://prove2.me/theorems/6d4a7918-d7b4-586e-9631-dbd0e359ec65
-- title:
--   Excise Cut: Leaf Cone Zero of
-- statement:
--   The Excise Cut construction uses the Leaf Cone Zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConeZeroPf.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConeZeroPf.lean#L62-L70

import Definitions.hex_68.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_LeafExciseCut
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC Pretriangulated
open LateralTheory.E.E8.ExciseCut.ConeZeroPf

theorem LateralTheory.E.E8.ExciseCut.LeafConeZero_of : LateralTheory.E.E8.ExciseCut.LeafConeZero := by sorry
