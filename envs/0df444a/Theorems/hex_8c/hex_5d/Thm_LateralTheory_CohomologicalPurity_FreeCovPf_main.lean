-- Prove2me | Theorems.hex_8c.hex_5d.Thm_LateralTheory_CohomologicalPurity_FreeCovPf_main
-- name    : LateralTheory.CohomologicalPurity.FreeCovPf.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:17.797073+00:00
-- url     : https://prove2.me/theorems/8c5d9ecf-e7e4-526e-b34b-5811ce7c4fe4
-- title:
--   Free Cov Pf: main
-- statement:
--   The Free Cov Pf construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCovPf.lean#L41-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCovPf.lean#L41-L93

import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ba.hex_ac.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCovPf
import Theorems.hex_85.hex_bd.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyPf_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.FreeCovPf
variable {X : Scheme.{0}} (U V : X.Opens)

theorem LateralTheory.CohomologicalPurity.FreeCovPf.main (R : Type) [CommRing R] :
    Epi (biprod.desc ((free R).map (yoneda.map (X.homOfLE (le_sup_left : U ≤ U ⊔ V))))
      ((free R).map (yoneda.map (X.homOfLE (le_sup_right : V ≤ U ⊔ V))))) := by sorry
