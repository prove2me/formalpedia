-- Prove2me | Theorems.hex_65.hex_59.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_hat_one
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.hat_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:08:08.098699+00:00
-- url     : https://prove2.me/theorems/65592350-1878-5685-a67c-1df26d15bb18
-- title:
--   Cyclotomic Twist Cohomology: hat one
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the hat one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/MatrixMapH1EqOnH1.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/MatrixMapH1EqOnH1.lean#L20-L22

import Definitions.hex_43.hex_33.Def_Formalism_WachLatticeTwists_SandwichH1Classes_HypothesisWGivesUnitCongruence
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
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
variable {ℓ : ℕ} [Fact ℓ.Prime] (R : Setup ℓ) {r : ℕ}

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.hat_one : hat R (1 : Matrix (Fin r) (Fin r) R.As) = 1 := by sorry
