-- Prove2me | Theorems.hex_ac.hex_77.Thm_LateralTheory_CohomologicalPurity_Thom_tn_red_cast
-- name    : LateralTheory.CohomologicalPurity.Thom.tn_red_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:37:26.697661+00:00
-- url     : https://prove2.me/theorems/ac7748c7-cfda-59aa-b8d9-21e771373182
-- title:
--   Thom: tn red cast
-- statement:
--   The Thom construction uses the tn red cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauNatPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauNatPf.lean#L12-L14

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_b9.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauNatPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.tn_red_cast {q r : ℕ} {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i')
    (x : Ht q E n i) : red q r E _ _ (x.cast hn hi) = Ht.cast hn hi (red q r E _ _ x) := by sorry
