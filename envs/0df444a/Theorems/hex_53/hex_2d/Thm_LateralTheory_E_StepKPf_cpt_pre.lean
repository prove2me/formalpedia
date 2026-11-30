-- Prove2me | Theorems.hex_53.hex_2d.Thm_LateralTheory_E_StepKPf_cpt_pre
-- name    : LateralTheory.E.StepKPf.cpt_pre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:13.108397+00:00
-- url     : https://prove2.me/theorems/532d0add-aa3e-5ae1-8cb7-50a033ccb43f
-- title:
--   Step KPf: cpt pre
-- statement:
--   The Step KPf construction uses the cpt pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction.lean#L50-L52

import Definitions.hex_62.hex_dd.Def_Development_EtaleCohomology_EtaleSheaves_ContStepPf
import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf
open LateralTheory LateralTheory.E LateralTheory.E.StepKPf
variable {J : Type} [SmallCategory J]

theorem LateralTheory.E.StepKPf.cpt_pre {Y X : Scheme.{0}} (e : Y ≅ X) (U : X.Opens) (hU : IsCompact (U : Set X)) :
    IsCompact ((e.hom ⁻¹ᵁ U : Y.Opens) : Set Y) := by sorry
