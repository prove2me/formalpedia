-- Prove2me | Theorems.hex_cd.hex_39.Thm_P2M_LateralTheory_E_DiscLvlPf_pull_comp__1ec887d58bce
-- name    : P2M_LateralTheory_E_DiscLvlPf_pull_comp__1ec887d58bce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:49.828616+00:00
-- url     : https://prove2.me/theorems/cd39dddb-6001-5fb6-980b-fae69c529fdb
-- title:
--   P2 M Lateral Theory E Disc Lvl Pf pull comp  1ec887d58bce: P2 M Lateral Theory E Disc Lvl Pf pull comp  1ec887d58bce
-- statement:
--   The P2 M Lateral Theory E Disc Lvl Pf pull comp  1ec887d58bce construction uses the P2 M Lateral Theory E Disc Lvl Pf pull comp  1ec887d58bce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L71-L75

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

theorem P2M_LateralTheory_E_DiscLvlPf_pull_comp__1ec887d58bce {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (F : Shv R) (n : ℤ) (x : HK R M F n) :
    HK.pull R (f ≫ g) F n x = HK.pull R f F n (HK.pull R g F n x) := by sorry

alias «LateralTheory».«E».«DiscLvlPf».«pull_comp'» := P2M_LateralTheory_E_DiscLvlPf_pull_comp__1ec887d58bce
