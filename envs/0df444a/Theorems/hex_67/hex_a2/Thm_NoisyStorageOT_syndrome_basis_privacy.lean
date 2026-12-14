-- Prove2me | Theorems.hex_67.hex_a2.Thm_NoisyStorageOT_syndrome_basis_privacy
-- name    : NoisyStorageOT.syndrome_basis_privacy
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:27:44.281921+00:00
-- url     : https://prove2.me/theorems/67a24e90-e618-55e2-9c06-edd86a706626
-- title:
--   Privacy amplification with syndromes before averaging over bases
-- statement:
--   For the registered protocol with both syndromes, bound the trace distance by the average over basis strings of the square root of the product of guessing probabilities on the hidden positions, with prefactor 2^((ell+k)/2-1). The complementary syndrome can have arbitrary length.
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3. Sections II.A and III, Lemma 1 with classical information, before Jensen and Lemma 4.

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_6d.hex_d1.Def_NoisyStorageOT_TwoUniversal
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_d4.hex_9f.Def_NoisyStorageOT_Protocol1
import Definitions.hex_81.hex_a0.Def_NoisyStorageOT_Protocol2
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

open NoisyStorageOT Matrix
open scoped Kronecker ComplexOrder

theorem NoisyStorageOT.syndrome_basis_privacy {m ℓ k k' : ℕ} (𝓕 : Finset (Hash m ℓ)) (h𝓕 : IsTwoUniversal 𝓕)
    {d : Fin m → ℕ} (S : (i : Fin m) → WildeQIT.QChannel (Fin 2) (Fin (d i)))
    (synBar : (Fin m → Basis) → (Fin m → Bool) → (Fin k → Bool))
    (synC : (Fin m → Basis) → (Fin m → Bool) → (Fin k' → Bool)) :
    deltaSecSyn 𝓕 S synBar synC ≤ (2 : ℝ)^(((ℓ:ℝ)+k)/2-1) *
      ((1/2^m : ℝ) * ∑ θ : Fin m → Basis, Real.sqrt
        (∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other)) := by sorry
