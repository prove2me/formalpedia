-- Prove2me | Theorems.hex_94.hex_f8.Thm_GlobalTheory_Proof_EqOneOfMembership_pow_prime_pow_eq_one
-- name    : GlobalTheory.Proof.EqOneOfMembership.pow_prime_pow_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:19:29.306317+00:00
-- url     : https://prove2.me/theorems/94f8a257-088d-5452-8497-1ea04eb5803d
-- title:
--   Eq One Of Membership: pow prime pow eq one
-- statement:
--   The Eq One Of Membership construction uses the pow prime pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L39-L44

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EqOneOfMembership
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser
open scoped TensorProduct
variable {O : Type} [CommRing O] [IsLocalRing O] {n : ℕ}

theorem GlobalTheory.Proof.EqOneOfMembership.pow_prime_pow_eq_one {A : Type} [Ring A] {g r : ℕ} (hg : g.Prime) (h0 : (g : A) = 0)
    {a : A} (ha : (a - 1) ^ r = 0) : a ^ g ^ r = 1 := by sorry
