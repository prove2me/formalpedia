-- Prove2me | Theorems.hex_6a.hex_6d.Thm_LateralTheory_E_ZModFlatnessFromBaerCriterion_res_flat
-- name    : LateralTheory.E.ZModFlatnessFromBaerCriterion.res_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:20.91613+00:00
-- url     : https://prove2.me/theorems/6a6de206-4ac9-5ada-94de-0479df9f1624
-- title:
--   ZMod Flatness From Baer Criterion: res flat
-- statement:
--   The ZMod Flatness From Baer Criterion construction uses the res flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistTensorRestriction.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistTensorRestriction.lean#L39-L44

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_fc.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_TwistTensorRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ZModFlatnessFromBaerCriterion

theorem LateralTheory.E.ZModFlatnessFromBaerCriterion.res_flat (hA : LeafInjSecInj) (hB : LeafInjFlatZMod) (q : ℕ) [NeZero q] (j t : ℤ) :
    FlatS ((res (ZMod q) (tw q j)).X t) := by sorry
