-- Prove2me | Theorems.hex_d3.hex_9a.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_hat_inj
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.hat_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:08:12.129304+00:00
-- url     : https://prove2.me/theorems/d39a9913-58fe-5b19-968d-82c2e49172d7
-- title:
--   Cyclotomic Twist Cohomology: hat inj
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the hat inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/MatrixMapH1EqOnH1.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/MatrixMapH1EqOnH1.lean#L24-L27

import Definitions.hex_43.hex_33.Def_Formalism_WachLatticeTwists_SandwichH1Classes_HypothesisWGivesUnitCongruence
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0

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

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.hat_inj {M0 h0 : ℕ} (F : R.Facts r M0 h0) {M M' : Matrix (Fin r) (Fin r) R.As}
    (h : hat R M = hat R M') : M = M' := by sorry
