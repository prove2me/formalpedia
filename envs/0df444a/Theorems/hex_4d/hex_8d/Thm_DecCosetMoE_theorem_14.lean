-- Prove2me | Theorems.hex_4d.hex_8d.Thm_DecCosetMoE_theorem_14
-- name    : DecCosetMoE.theorem_14
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:57.698226+00:00
-- url     : https://prove2.me/theorems/4d8d89e4-3a46-51d8-95fc-7822744d3874
-- title:
--   Theorem 14 (SDE-CORR implies strong CPA)
-- statement:
--   Every SDE scheme that is SDE-CORR secure (Definition 22: for every admissible challenge sampler and every QPT adversary the winning probability is at most $\frac12+\mathrm{negl}$) satisfies strong-CPA anti-piracy security (Definition 19): for every inverse polynomial $\gamma$ and every QPT adversary, the probability that both $\gamma$-good CPA tests $1[P^{cpa}_{D_X}\ge\frac12+\gamma]$ accept is negligible.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 14, p. 38

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 14 (Correlated challenges decision security imply strong CPA)**
(arXiv:2608.18841v2, Theorem 14, p. 38). Every SDE-CORR-secure SDE scheme (Definition 22) satisfies
SDE-STRONG-CPA security (Definition 19): for every inverse polynomial `γ` and every QPT adversary,
both `γ`-good CPA tests accept with negligible probability. -/
theorem theorem_14 (G : GateSet) (S : SDEScheme) (hS : S.IsSDE G) (hcorr : SDECorrSecure G S) :
    StrongCpaSecure G S := by sorry

end DecCosetMoE
