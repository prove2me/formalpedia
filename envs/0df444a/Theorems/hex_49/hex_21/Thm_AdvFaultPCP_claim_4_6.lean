-- Prove2me | Theorems.hex_49.hex_21.Thm_AdvFaultPCP_claim_4_6
-- name    : AdvFaultPCP.claim_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:26.826222+00:00
-- url     : https://prove2.me/theorems/4921f860-5b6b-50b0-9df0-4d026375ac76
-- title:
--   Claim 4.6: every permutation of the [2^s]^u sub-block of K′_1 by a transversal-structure circuit in time O((su)^2) (corrected: π a permutation of [2^s]^u)
-- statement:
--   Let $k'=8k$, $s=\lceil\log_2k\rceil+2$ and $[2^s]^u_1\subseteq K'_1=[k']^u$. There is an absolute constant $C$ such that for every prime power $q$, $u\ge4$, $k\ge1$ and every permutation $\pi$ of $[2^s]^u$, there is a circuit using space $K'_{[3]}$ and gate set $\mathcal G$ with transversal structure that permutes the dits in $[2^s]^u_1$ by $\pi$ in time at most $C(su)^2$; dits in $K'_{[3]}\setminus[2^s]^u_1$ may be acted on arbitrarily.
--
--   Differences from the source:
--   - correction: "π : [2s]^u × [2s]^u" → π a permutation of [2^s]^u; reason: superscripts lost and × for →; the proof (p. 40) applies Lemma 4.4 to a permutation of [2^s]^u ≅ [2]^{su}
--   - reading: time O(su)^2 → ≤ C (su)^2 with C absolute, chosen before q, u, k; reason: an O(·) of the statement
--   - reading: permutes the dits by π → the value of dit κ is at π(κ) at the end: y_{π(κ)} = x_κ; reason: the other convention is the same statement for π^{−1}
--   - encoding: [2^s]^u ⊆ [k′]^u and the blocks K′_b → the subtype of Fin u → Fin (8k) with all coordinates < 2^s; blocks Fin 3, K′_1 is block 0; reason: Lean conventions; no instance changes
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 4.6 (proof of Lemma 4.3), p. 40

import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_57.hex_fc.Def_AdvFaultPCP_Transversal

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 4.6 (proof of Lemma 4.3; arXiv:2608.16860v1, p. 40). With `k' = 8k`,
`s = ⌈log₂ k⌉ + 2` and `[2^s]^u_1 ⊆ K'_1` the dits of the first block `K'_1 = [k']^u` whose
coordinates are all `< 2^s` (`4k ≤ 2^s ≤ 8k`), for every permutation `π` of `[2^s]^u` there is a
circuit using space `K'_{[3]}` and gate set `{Init, Term, X^*, CX^*, CCX^*}` with transversal
structure that permutes the dits of `[2^s]^u_1` by `π` (the value of dit `κ` moves to `π(κ)`) in
time `O(su)^2`, i.e. at most `C (su)^2` for an absolute constant `C`; the dits of
`K'_{[3]} ∖ [2^s]^u_1` may be acted on arbitrarily. -/
theorem claim_4_6 : ∃ Cc : ℝ, 0 < Cc ∧ ∀ (F : Type) [Field F] [Fintype F] (u k : ℕ), 4 ≤ u → 1 ≤ k →
    ∀ π : Equiv.Perm {κ : Fin u → Fin (8 * k) // ∀ i, (κ i : ℕ) < 2 ^ (Nat.clog 2 k + 2)},
    ∃ R : Circuit F (Fin 3 × (Fin u → Fin (8 * k))),
      R.act 0 = Finset.univ ∧ R.act R.T = Finset.univ ∧ UsesGateSet R (stdGates F) ∧
      HasTransversalStructure R ∧
      (R.T : ℝ) ≤ Cc * (((Nat.clog 2 k + 2 : ℕ) : ℝ) * u) ^ 2 ∧
      ∀ (x : Fin 3 × (Fin u → Fin (8 * k)) → F) κ, R.run x R.T (0, (π κ).1) = x (0, κ.1) := by sorry

end AdvFaultPCP
