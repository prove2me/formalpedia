-- Prove2me | Theorems.hex_4e.hex_df.Thm_DecCosetMoE_theorem_15
-- name    : DecCosetMoE.theorem_15
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:49:35.014576+00:00
-- url     : https://prove2.me/theorems/4edf1503-8c8b-511c-86c8-6ef9a6fe7520
-- title:
--   Theorem 15 (Separate mode is exactly CPA+)
-- statement:
--   For every SDE scheme, security in SDE-CORR restricted to adversaries choosing separate mode (SDE-CORR|IND) is equivalent to CPA+ security (Definition 18), and equivalent to strong-CPA security (Definition 19).
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - encoding: adversaries restricted to separate mode → the SDE-CORR game in which choosing identical mode loses; reason: an adversary choosing identical mode does no better than one choosing separate mode in those branches
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 15, p. 43

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 15 (Separate mode is exactly CPA⁺)** (arXiv:2608.18841v2, Theorem 15, p. 43). Let
SDE-CORR|IND be the game of Definition 22 restricted to adversaries that choose separate mode.
Security in this game is equivalent to CPA⁺ security (Definition 18), and hence to strong-CPA
security (Definition 19). -/
theorem theorem_15 (G : GateSet) (S : SDEScheme) (hS : S.IsSDE G) :
    (CorrSecure G S (fun _ mode => mode = false) ↔ CpaPlusSecure G S) ∧
      (CorrSecure G S (fun _ mode => mode = false) ↔ StrongCpaSecure G S) := by sorry

end DecCosetMoE
