-- Prove2me | Theorems.hex_db.hex_1c.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_ht_kill
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.ht_kill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:50:38.720366+00:00
-- url     : https://prove2.me/theorems/db1c0d9a-79f6-58d5-b2da-ea8a5f36d9b6
-- title:
--   Cyclotomic Twist Cohomology: ht kill
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the ht kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean#L34-L41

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

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.ht_kill {V : Type} [AddCommGroup V] [Module ℤ_[ℓ] V] (f : V →ₗ[ℤ_[ℓ]] V) (w : ℤ_[ℓ]ˣ)
    (U : Finset ℤ) (i u : ℤ) (hu : u ∈ U) (x : V) (hx : f x = ((w ^ (i - u) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x) :
    aeval f (HTpoly ℓ w U i) x = 0 := by sorry
