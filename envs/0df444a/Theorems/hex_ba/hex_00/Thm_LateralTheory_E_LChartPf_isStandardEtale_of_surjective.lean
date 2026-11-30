-- Prove2me | Theorems.hex_ba.hex_00.Thm_LateralTheory_E_LChartPf_isStandardEtale_of_surjective
-- name    : LateralTheory.E.LChartPf.isStandardEtale_of_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:05:05.543358+00:00
-- url     : https://prove2.me/theorems/ba00ba5b-b834-570f-97a4-016d9681f697
-- title:
--   LChart Pf: is Standard Etale of surjective
-- statement:
--   The LChart Pf construction uses the is Standard Etale of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LChartPf.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LChartPf.lean#L18-L21

import Definitions.hex_bd.hex_28.Def_Development_EtaleCohomology_EtaleSheaves_LEtaleLiftPf
import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LChartPf

theorem LateralTheory.E.LChartPf.isStandardEtale_of_surjective (A : Type) [CommRing A] (A' : Type) [CommRing A'] [Algebra A A']
    [Algebra.Etale A A'] (g : A') (hs : Function.Surjective (algebraMap A (Localization.Away g))) :
    Algebra.IsStandardEtale A (Localization.Away g) := by sorry
