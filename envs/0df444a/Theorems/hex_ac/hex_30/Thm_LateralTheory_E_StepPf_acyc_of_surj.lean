-- Prove2me | Theorems.hex_ac.hex_30.Thm_LateralTheory_E_StepPf_acyc_of_surj
-- name    : LateralTheory.E.StepPf.acyc_of_surj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:28.027017+00:00
-- url     : https://prove2.me/theorems/ac30fc1b-17e1-57d5-a6b6-e11336f40747
-- title:
--   Step Pf: acyc of surj
-- statement:
--   The Step Pf construction uses the acyc of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StepPf.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StepPf.lean#L29-L33

import Definitions.hex_57.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_AICAcycPf
import Definitions.hex_8c.hex_62.Def_Development_EtaleCohomology_EtaleSheaves_StepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.AICAcycPf
open LateralTheory LateralTheory.E LateralTheory.E.StepPf

theorem LateralTheory.E.StepPf.acyc_of_surj (q : ℕ) {V X : Scheme.{0}} (g : V ⟶ X) [IsOpenImmersion g] (hg : Set.range g = Set.univ)
    (h : Acyc q (sch.obj V)) : Acyc q (sch.obj X) := by sorry
