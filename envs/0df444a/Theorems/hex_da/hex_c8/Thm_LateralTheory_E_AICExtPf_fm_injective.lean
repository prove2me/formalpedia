-- Prove2me | Theorems.hex_da.hex_c8.Thm_LateralTheory_E_AICExtPf_fm_injective
-- name    : LateralTheory.E.AICExtPf.fm_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:39:38.984874+00:00
-- url     : https://prove2.me/theorems/dac80c86-be44-570f-85ff-2005b0ab8f44
-- title:
--   AICExt Pf: fm injective
-- statement:
--   The AICExt Pf construction uses the fm injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension.lean#L43-L48

import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_bd.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf

theorem LateralTheory.E.AICExtPf.fm_injective (C : CommRingCat.{0}) (i j : ℕ) (h : i ≤ j) : Function.Injective (fm C i j h) := by sorry
