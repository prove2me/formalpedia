-- Prove2me | Theorems.hex_a5.hex_fc.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_pr_zsmul
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.pr_zsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:52:08.185684+00:00
-- url     : https://prove2.me/theorems/a5fcebb0-594d-4ebd-bfd2-fe4b9699a7f3
-- title:
--   Cyclotomic Twist Cohomology: pr zsmul
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the pr zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean#L31-L32

import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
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
variable {ℓ : ℕ} [Fact ℓ.Prime] (Tt : TateTr ℓ) {r : ℕ}

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.pr_zsmul (c : ℤ_[ℓ]) (y : Tt.Oi) : Tt.pr (c • y) = c • Tt.pr y := by sorry
