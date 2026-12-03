-- Prove2me | Theorems.hex_96.hex_6e.Thm_LateralTheory_E_OverMVPf_kk_r
-- name    : LateralTheory.E.OverMVPf.kk_r
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:32:03.928255+00:00
-- url     : https://prove2.me/theorems/966e64e8-5bd7-5824-9385-99c2e76dc74c
-- title:
--   Over MVPf: kk r
-- statement:
--   The Over MVPf construction uses the kk r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L86-L89

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
open LateralTheory LateralTheory.E LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}

theorem LateralTheory.E.OverMVPf.kk_r (p : X ⟶ S) (V W : S.Opens) : kk p V W ≫ resO p (inf_le_right : V ⊓ W ≤ W) = pullback.snd _ _ := by sorry
