-- Prove2me | Theorems.hex_4d.hex_81.Thm_LateralTheory_E_OverMVPf_kk_nat
-- name    : LateralTheory.E.OverMVPf.kk_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:32:04.108051+00:00
-- url     : https://prove2.me/theorems/4d810932-4dea-5a33-ad32-a64443a453a6
-- title:
--   Over MVPf: kk nat
-- statement:
--   The Over MVPf construction uses the kk nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L118-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L118-L124

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
import Theorems.hex_f0.hex_9d.Thm_LateralTheory_E_InjStepPf_fO_res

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

theorem LateralTheory.E.OverMVPf.kk_nat {Y : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) (V W : S.Opens) :
    kk (f ≫ p) V W ≫ fO f p (V ⊓ W) = pullback.map _ _ _ _ (fO f p V) (fO f p W) (fO f p (V ⊔ W))
      (fO_res f p le_sup_left) (fO_res f p le_sup_right) ≫ kk p V W := by sorry
