-- Prove2me | Theorems.hex_5b.hex_bb.Thm_LateralTheory_E_InjStepPf_resO_comp
-- name    : LateralTheory.E.InjStepPf.resO_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:57:48.93313+00:00
-- url     : https://prove2.me/theorems/5bbbcfb1-2065-5a13-bdf7-cc67745364bb
-- title:
--   Inj Step Pf: res O comp
-- statement:
--   The Inj Step Pf construction uses the res O comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/InjStepPf.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/InjStepPf.lean#L22-L24

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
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
open LateralTheory LateralTheory.E LateralTheory.E.InjStepPf
variable {X S : Scheme.{0}}

theorem LateralTheory.E.InjStepPf.resO_comp (p : X ⟶ S) {V W U : S.Opens} (h1 : V ≤ W) (h2 : W ≤ U) :
    resO p h1 ≫ resO p h2 = resO p (h1.trans h2) := by sorry
