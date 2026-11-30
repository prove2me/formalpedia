-- Prove2me | Theorems.hex_51.hex_29.Thm_P2M_LateralTheory_E_DiscLvlPf_pull_id__fb3f23e15f92
-- name    : P2M_LateralTheory_E_DiscLvlPf_pull_id__fb3f23e15f92
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:47.901138+00:00
-- url     : https://prove2.me/theorems/5129810c-a529-5014-b446-eecd6612ea53
-- title:
--   P2 M Lateral Theory E Disc Lvl Pf pull id  fb3f23e15f92: P2 M Lateral Theory E Disc Lvl Pf pull id  fb3f23e15f92
-- statement:
--   The P2 M Lateral Theory E Disc Lvl Pf pull id  fb3f23e15f92 construction uses the P2 M Lateral Theory E Disc Lvl Pf pull id  fb3f23e15f92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L77-L80

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_d7.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_DiscLvlPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DiscLvlPf
variable (R : Type) [CommRing R]

theorem P2M_LateralTheory_E_DiscLvlPf_pull_id__fb3f23e15f92 (K : Cx R) (F : Shv R) (n : ℤ) (x : HK R K F n) : HK.pull R (𝟙 K) F n x = x := by sorry

alias «LateralTheory».«E».«DiscLvlPf».«pull_id'» := P2M_LateralTheory_E_DiscLvlPf_pull_id__fb3f23e15f92
