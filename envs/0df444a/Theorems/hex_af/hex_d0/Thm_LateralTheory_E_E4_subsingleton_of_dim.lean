-- Prove2me | Theorems.hex_af.hex_d0.Thm_LateralTheory_E_E4_subsingleton_of_dim
-- name    : LateralTheory.E.E4.subsingleton_of_dim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:27:49.281144+00:00
-- url     : https://prove2.me/theorems/afd09358-e039-4e52-a4c6-c6420f3c07c1
-- title:
--   E4: subsingleton of dim
-- statement:
--   The E4 construction uses the subsingleton of dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtPf.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtPf.lean#L23-L24

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_f1.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafPtPf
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
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.subsingleton_of_dim {X : Scheme.{0}} [IsIntegral X] (hd : topologicalKrullDim X ≤ 0) : Subsingleton X := by sorry
