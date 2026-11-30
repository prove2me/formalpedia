-- Prove2me | Theorems.hex_79.hex_5d.Thm_UpperTheory_V_ConeExtensionAcyclic_nerve_compact
-- name    : UpperTheory.V.ConeExtensionAcyclic.nerve_compact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:17:59.213515+00:00
-- url     : https://prove2.me/theorems/795d022d-7fdc-5c87-bf28-a0d1e5b33074
-- title:
--   Cone Extension Acyclic: nerve compact
-- statement:
--   The Cone Extension Acyclic construction uses the nerve compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/NerveCompact.lean#L29-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/NerveCompact.lean#L29-L83

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_d0.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveSep
import Definitions.hex_aa.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveCut
import Definitions.hex_98.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycUnion
import Definitions.hex_ed.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycCone
import Definitions.hex_ce.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.nerve_compact :
    ∀ {I F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (X : Set F) (A : I → Set F), IsCompact X → Convex ℝ X → X.Nonempty → (∀ i, IsClosed (A i)) → (∀ i, Convex ℝ (A i)) → {i | (X ∩ A i).Nonempty}.Finite → (∀ x ∈ X, ∃ i, x ∈ A i) → Acyc (nerve X A) := by sorry
