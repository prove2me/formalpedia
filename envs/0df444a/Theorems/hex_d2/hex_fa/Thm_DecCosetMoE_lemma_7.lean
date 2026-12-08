-- Prove2me | Theorems.hex_d2.hex_fa.Thm_DecCosetMoE_lemma_7
-- name    : DecCosetMoE.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:22.057701+00:00
-- url     : https://prove2.me/theorems/d2fa182a-ce63-55f9-a40d-015d4f8d73f3
-- title:
--   Lemma 7 (Strong CPA implies IDEN-CPA against separable attacks)
-- statement:
--   Every strong-CPA-secure SDE scheme satisfies IDEN-CPA security against separable attacks: for every QPT $(A,B,C)$ whose joint receiver state, conditioned on the public key and all classical information output by $A$, is a mixture of product states, the IDEN-CPA winning probability is at most $\frac12+\mathrm{negl}$.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - encoding: the normalized conditional state is a mixture of product states → the subnormalized block for each (pk, y) is a finite sum of tensor products of PSD operators; reason: equivalent up to the positive normalization; finite sums suffice by Carathéodory
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 7, p. 45

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Lemma 7 (Strong CPA implies IDEN-CPA against separable attacks)** (arXiv:2608.18841v2,
Lemma 7, p. 45). Every strong-CPA-secure SDE scheme satisfies IDEN-CPA security against separable
attacks (attacks whose joint receiver state, conditioned on the public key and all classical
information output by the splitter, is a mixture of product states). -/
theorem lemma_7 (G : GateSet) (S : SDEScheme) (hS : S.IsSDE G) (h : StrongCpaSecure G S) :
    IdenCpaSepSecure G S := by sorry

end DecCosetMoE
