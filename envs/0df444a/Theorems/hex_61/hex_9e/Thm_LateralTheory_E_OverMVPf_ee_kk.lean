-- Prove2me | Theorems.hex_61.hex_9e.Thm_LateralTheory_E_OverMVPf_ee_kk
-- name    : LateralTheory.E.OverMVPf.ee_kk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:32:01.967587+00:00
-- url     : https://prove2.me/theorems/619e1912-237e-581e-b8f2-09fb277c2e1c
-- title:
--   Over MVPf: ee kk
-- statement:
--   The Over MVPf construction uses the ee kk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L96-L100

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

theorem LateralTheory.E.OverMVPf.ee_kk (p : X ⟶ S) (V W : S.Opens) : ee p V W ≫ kk p V W = 𝟙 _ := by sorry
