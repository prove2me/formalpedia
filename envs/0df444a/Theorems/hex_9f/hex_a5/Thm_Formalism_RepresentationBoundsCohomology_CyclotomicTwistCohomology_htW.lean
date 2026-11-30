-- Prove2me | Theorems.hex_9f.hex_a5.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_htW
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.htW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:51:49.586425+00:00
-- url     : https://prove2.me/theorems/9fa5fdd5-be4b-46a5-b442-bd120c830fe8
-- title:
--   Cyclotomic Twist Cohomology: ht W
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the ht W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean#L43-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean#L43-L133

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

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.htW : StatHTW := by sorry
