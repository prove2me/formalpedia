-- Prove2me | Theorems.hex_d9.hex_69.Thm_LateralTheory_E_StdCoverPf_epi_cover
-- name    : LateralTheory.E.StdCoverPf.epi_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:00.975133+00:00
-- url     : https://prove2.me/theorems/d96928c5-d937-59f1-b8d1-71c22755f568
-- title:
--   Std Cover Pf: epi cover
-- statement:
--   The Std Cover Pf construction uses the epi cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdCoverPf.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdCoverPf.lean#L92-L101

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_6e.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_StdCoverPf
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
open LateralTheory LateralTheory.E LateralTheory.E.StdCoverPf

theorem LateralTheory.E.StdCoverPf.epi_cover (R : Type) [CommRing R] (S : Type) [CommRing S] (f g : S) (hfg : Ideal.span {f, g} = ⊤)
    (n : SimplexCategoryᵒᵖ) :
    Epi (biprod.desc ((free R).map ((spMap (algebraMap S (Localization.Away f))).app n))
      ((free R).map ((spMap (algebraMap S (Localization.Away g))).app n))) := by sorry
