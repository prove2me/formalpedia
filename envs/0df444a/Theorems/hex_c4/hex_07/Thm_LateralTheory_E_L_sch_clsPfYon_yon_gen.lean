-- Prove2me | Theorems.hex_c4.hex_07.Thm_LateralTheory_E_L_sch_clsPfYon_yon_gen
-- name    : LateralTheory.E.L_sch_clsPfYon.yon_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:11.235797+00:00
-- url     : https://prove2.me/theorems/c40746b7-d2f0-5800-abba-9678e9935aaf
-- title:
--   L sch cls Pf Yon: yon gen
-- statement:
--   The L sch cls Pf Yon construction uses the yon gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LSchClsPfYon.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LSchClsPfYon.lean#L26-L32

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_d9.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_LSchClsPfYon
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
open LateralTheory LateralTheory.E LateralTheory.E.L_sch_clsPfYon
variable (R : Type) [CommRing R]

theorem LateralTheory.E.L_sch_clsPfYon.yon_gen (G : Shv R) (X : Scheme.{0}) (z : Sec G X) : Sec.map (yon R G X z) (freeGen R _ X (𝟙 X)) = z := by sorry
