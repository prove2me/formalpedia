-- Prove2me | Theorems.hex_ba.hex_1e.Thm_GlobalTheory_Proof_EqOneOfMembership_exists_pow_eq_one
-- name    : GlobalTheory.Proof.EqOneOfMembership.exists_pow_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:19:25.449137+00:00
-- url     : https://prove2.me/theorems/ba1e3927-70d6-5557-828b-cefa8349c36a
-- title:
--   Eq One Of Membership: exists pow eq one
-- statement:
--   The Eq One Of Membership construction uses the exists pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L46-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L46-L72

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

theorem GlobalTheory.Proof.EqOneOfMembership.exists_pow_eq_one {g : ℕ} (hg : g.Prime) (hgm : (g : O) ∈ IsLocalRing.maximalIdeal O)
    {M : Matrix (Fin n) (Fin n) O}
    (hM : IsNilpotent (M.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)) - 1))
    (hfin : IsOfFinOrder M) : ∃ a : ℕ, M ^ g ^ a = 1 := by sorry
