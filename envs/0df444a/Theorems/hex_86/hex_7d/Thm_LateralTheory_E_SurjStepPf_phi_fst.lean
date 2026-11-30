-- Prove2me | Theorems.hex_86.hex_7d.Thm_LateralTheory_E_SurjStepPf_phi_fst
-- name    : LateralTheory.E.SurjStepPf.phi_fst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:58:57.920558+00:00
-- url     : https://prove2.me/theorems/867d49bb-4358-4442-aeec-54f1b528c3c7
-- title:
--   Surj Step Pf: phi fst
-- statement:
--   The Surj Step Pf construction uses the phi fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjStepPf.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjStepPf.lean#L85-L86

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

theorem LateralTheory.E.SurjStepPf.phi_fst (p : X ⟶ S) (V W : S.Opens) : phi p V W ≫ resO p inf_le_left = pullback.fst _ _ := by sorry
