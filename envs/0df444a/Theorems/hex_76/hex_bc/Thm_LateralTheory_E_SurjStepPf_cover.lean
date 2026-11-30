-- Prove2me | Theorems.hex_76.hex_bc.Thm_LateralTheory_E_SurjStepPf_cover
-- name    : LateralTheory.E.SurjStepPf.cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:57:58.39218+00:00
-- url     : https://prove2.me/theorems/76bcc4b4-1dd8-545e-90e6-51bbf4778c71
-- title:
--   Surj Step Pf: cover
-- statement:
--   The Surj Step Pf construction uses the cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjStepPf.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjStepPf.lean#L60-L66

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Definitions.hex_cc.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_SurjStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf
open LateralTheory LateralTheory.E LateralTheory.E.SurjStepPf
set_option linter.unusedSimpArgs false
variable {X S : Scheme.{0}}

theorem LateralTheory.E.SurjStepPf.cover (p : X ⟶ S) (V W : S.Opens) :
    Set.range (resO p (le_sup_left : V ≤ V ⊔ W)) ∪ Set.range (resO p (le_sup_right : W ≤ V ⊔ W)) = Set.univ := by sorry
