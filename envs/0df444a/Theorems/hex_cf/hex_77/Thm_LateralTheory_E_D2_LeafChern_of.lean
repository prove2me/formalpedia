-- Prove2me | Theorems.hex_cf.hex_77.Thm_LateralTheory_E_D2_LeafChern_of
-- name    : LateralTheory.E.D2.LeafChern_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:53.905382+00:00
-- url     : https://prove2.me/theorems/cf77206e-c8d2-53f3-8718-c3fe54b66bc5
-- title:
--   D2: Leaf Chern of
-- statement:
--   The D2 construction uses the Leaf Chern of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChernPf.lean#L82-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChernPf.lean#L82-L119

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_1c.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafChernPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2
open ChernPf

theorem LateralTheory.E.D2.LeafChern_of : LeafChern := by sorry
