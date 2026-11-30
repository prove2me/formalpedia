-- Prove2me | Theorems.hex_6e.hex_58.Thm_P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_map_inj___28b6ec041127
-- name    : P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_map_inj___28b6ec041127
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:06:56.177344+00:00
-- url     : https://prove2.me/theorems/6e587f9a-755e-585a-a17a-ca0e37aebcc7
-- title:
--   P2 M Formalism Representation Bounds Cohomology Cyclotomic Twist Cohomology map inj   28b6ec041127: P2 M Formalism Representation Bounds Cohomology Cyclotomic Twist Cohomology map inj   28b6ec041127
-- statement:
--   The P2 M Formalism Representation Bounds Cohomology Cyclotomic Twist Cohomology map inj   28b6ec041127 construction uses the P2 M Formalism Representation Bounds Cohomology Cyclotomic Twist Cohomology map inj   28b6ec041127 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/MatrixMapH1EqOnH1.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/MatrixMapH1EqOnH1.lean#L29-L32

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

theorem P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_map_inj___28b6ec041127 {M0 h0 : ℕ} (F : R.Facts r M0 h0) {M M' : Matrix (Fin r) (Fin r) R.AA}
    (h : M.map R.ι = M'.map R.ι) : M = M' := by sorry

alias «Formalism».«RepresentationBoundsCohomology».«CyclotomicTwistCohomology».«map_inj_ι» := P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_map_inj___28b6ec041127
