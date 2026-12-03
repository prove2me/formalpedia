-- Prove2me | Theorems.hex_8d.hex_73.Thm_LateralTheory_E_OverMVPf_kk_l
-- name    : LateralTheory.E.OverMVPf.kk_l
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:32:04.152387+00:00
-- url     : https://prove2.me/theorems/8d73a168-f556-5e79-8e52-9d1c30bbad65
-- title:
--   Over MVPf: kk l
-- statement:
--   The Over MVPf construction uses the kk l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L81-L84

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

theorem LateralTheory.E.OverMVPf.kk_l (p : X ⟶ S) (V W : S.Opens) : kk p V W ≫ resO p (inf_le_left : V ⊓ W ≤ V) = pullback.fst _ _ := by sorry
