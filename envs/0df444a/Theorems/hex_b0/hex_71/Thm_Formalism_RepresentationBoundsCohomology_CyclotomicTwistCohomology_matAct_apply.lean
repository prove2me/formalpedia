-- Prove2me | Theorems.hex_b0.hex_71.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_matAct_apply
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.matAct_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:36:36.605494+00:00
-- url     : https://prove2.me/theorems/b0710f17-368c-5640-aedd-d28283acad3c
-- title:
--   Cyclotomic Twist Cohomology: mat Act apply
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the mat Act apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/SandwichCompositeOnH1.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/SandwichCompositeOnH1.lean#L75-L79

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.matAct_apply {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] {r : ℕ}
    (V : Matrix (Fin r) (Fin r) R) (g0 : X →ₗ[R] X) (v : Fin r → X) :
    matAct V g0 v = fun k => ∑ t, V k t • g0 (v t) := by sorry
