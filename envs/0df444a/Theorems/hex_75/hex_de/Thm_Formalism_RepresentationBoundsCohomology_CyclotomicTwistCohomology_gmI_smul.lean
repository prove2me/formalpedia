-- Prove2me | Theorems.hex_75.hex_de.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_gmI_smul
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.gmI_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:50:32.92177+00:00
-- url     : https://prove2.me/theorems/75de90ca-e7fc-5635-a097-e95775987a13
-- title:
--   Cyclotomic Twist Cohomology: gm I smul
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the gm I smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean#L27-L29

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

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.gmI_smul (Vm : Matrix (Fin r) (Fin r) Tt.Om) (w : ℤ_[ℓ]ˣ) (j : ℤ) (a : Tt.Om) (v : Fin r → Tt.Om) :
    Tt.gmI Vm w j (a • v) = a • Tt.gmI Vm w j v := by sorry
