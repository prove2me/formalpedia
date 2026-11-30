-- Prove2me | Theorems.hex_90.hex_53.Thm_P2M_LateralTheory_CohomologicalPurity_Thom_pull_cpow__69aa7753321e
-- name    : P2M_LateralTheory_CohomologicalPurity_Thom_pull_cpow__69aa7753321e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:44.533906+00:00
-- url     : https://prove2.me/theorems/905310f8-19db-52ce-86ec-2dba05431da3
-- title:
--   P2 M Lateral Theory Cohomological Purity Thom pull cpow  69aa7753321e: P2 M Lateral Theory Cohomological Purity Thom pull cpow  69aa7753321e
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Thom pull cpow  69aa7753321e construction uses the P2 M Lateral Theory Cohomological Purity Thom pull cpow  69aa7753321e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBPf.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBPf.lean#L45-L52

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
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

theorem P2M_LateralTheory_CohomologicalPurity_Thom_pull_cpow__69aa7753321e (hA : DivisorNaturality) (q : ℕ) [NeZero q] {E E' : Spc} (f : E ⟶ E') (hE : Inv q E')
    (x : Ht q E' 2 1) (k : ℕ) : pull _ f _ _ (cpow q x k) = cpow q (pull _ f _ _ x) k := by sorry

alias «LateralTheory».«CohomologicalPurity».«Thom».«pull_cpow'» := P2M_LateralTheory_CohomologicalPurity_Thom_pull_cpow__69aa7753321e
