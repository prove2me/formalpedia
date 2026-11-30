-- Prove2me | Theorems.hex_4c.hex_a5.Thm_LateralTheory_E_CoverPf_dies_add
-- name    : LateralTheory.E.CoverPf.dies_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:57:51.94785+00:00
-- url     : https://prove2.me/theorems/4ca5e879-ebd1-58b3-8faa-965c5049ad90
-- title:
--   Cover Pf: dies add
-- statement:
--   The Cover Pf construction uses the dies add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverPf.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverPf.lean#L24-L51

import Definitions.hex_00.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_AcycQAPf
import Definitions.hex_8b.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_CoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.AcycQAPf
open LateralTheory LateralTheory.E LateralTheory.E.CoverPf

theorem LateralTheory.E.CoverPf.dies_add (hQ : QAClosed) (hM : MV) (h1 : A1) {q : ℕ} {i n : ℤ} (hk : MVHyp q i n)
    {S : Type} [CommRing S] (hS : QA S) (hq : IsUnit (q : S)) (x : Ht q (sp S) (n + 1) i) (f g : S)
    (hf : pull _ (spMap (algebraMap S (Localization.Away f))) _ _ x = 0)
    (hg : pull _ (spMap (algebraMap S (Localization.Away g))) _ _ x = 0) :
    pull _ (spMap (algebraMap S (Localization.Away (f + g)))) _ _ x = 0 := by sorry
