-- Prove2me | Theorems.hex_55.hex_90.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_gXI_coe
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.gXI_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:51:49.597522+00:00
-- url     : https://prove2.me/theorems/55904382-323a-43ce-ab62-4b1e64899215
-- title:
--   Cyclotomic Twist Cohomology: g XI coe
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the g XI coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean#L14-L19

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

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.gXI_coe (Vm : Matrix (Fin r) (Fin r) Tt.Om) (w : ℤ_[ℓ]ˣ) (j : ℤ) (v : Fin r → Tt.Xm) (t : Fin r) :
    ((Tt.gXI Vm w j v t : Tt.Xm) : Tt.Oi) = ∑ q, Tt.Vi Vm w j t q • Tt.g0 (v q : Tt.Oi) := by sorry
