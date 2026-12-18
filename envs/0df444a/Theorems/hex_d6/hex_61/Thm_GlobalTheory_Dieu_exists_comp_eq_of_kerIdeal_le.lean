-- Prove2me | Theorems.hex_d6.hex_61.Thm_GlobalTheory_Dieu_exists_comp_eq_of_kerIdeal_le
-- name    : GlobalTheory.Dieu.exists_comp_eq_of_kerIdeal_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:52:26.815153+00:00
-- url     : https://prove2.me/theorems/d6611bb8-d94d-5f59-b97e-361520ba491d
-- title:
--   Dieu: exists comp eq of ker Ideal le
-- statement:
--   The Dieu construction uses the exists comp eq of ker Ideal le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupExistsFactorThroughIsogeny.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupExistsFactorThroughIsogeny.lean#L21-L44

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivHomDivisibleByPowOfKillsPowTorsionStatement
import Definitions.hex_26.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupExistsFactorThroughIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu WithConv
open GlobalTheory GlobalTheory.Dieu

theorem GlobalTheory.Dieu.exists_comp_eq_of_kerIdeal_le : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (G Q H : PDivGroup p k) (m : ℕ) (q : G ⟶ Q) (q' : Q ⟶ G) (f : G ⟶ H),
    q ≫ q' = (p : ℤ_[p]) ^ m • 𝟙 G → q' ≫ q = (p : ℤ_[p]) ^ m • 𝟙 Q →
    kerIdeal (f.app m) ≤ kerIdeal (q.app m) → ∃ g : Q ⟶ H, q ≫ g = f := by sorry
