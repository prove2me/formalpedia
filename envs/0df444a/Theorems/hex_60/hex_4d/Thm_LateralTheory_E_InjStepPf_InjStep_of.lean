-- Prove2me | Theorems.hex_60.hex_4d.Thm_LateralTheory_E_InjStepPf_InjStep_of
-- name    : LateralTheory.E.InjStepPf.InjStep_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:00.522595+00:00
-- url     : https://prove2.me/theorems/604dc280-b3bf-544e-be24-b0f1a783cfd9
-- title:
--   Inj Step Pf: Inj Step of
-- statement:
--   The Inj Step Pf construction uses the Inj Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/InjStepPf.lean#L87-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/InjStepPf.lean#L87-L119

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

theorem LateralTheory.E.InjStepPf.InjStep_of (hT : TwoStep) (hE : EmptyH) : InjStep := by sorry
