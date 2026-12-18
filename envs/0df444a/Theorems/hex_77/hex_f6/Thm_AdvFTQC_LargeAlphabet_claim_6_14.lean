-- Prove2me | Theorems.hex_77.hex_f6.Thm_AdvFTQC_LargeAlphabet_claim_6_14
-- name    : AdvFTQC.LargeAlphabet.claim_6_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:38.173291+00:00
-- url     : https://prove2.me/theorems/77f668a9-7b68-5826-9e4b-7c3b591aca44
-- title:
--   Claim 6.14 — permutations of the hypercube $[2^s]^u$ inside $K_{[\bar b]}$ by transversal $\{\mathrm{Init}_Z,X_*,CCX_*\}$ circuits in time $O((su)^2)$ (corrected: $\pi:[2^s]^u\to[2^s]^u$)
-- statement:
--   (In the proof of Lemma 6.11.) Let $u\ge4$, $\bar b=2\cdot4^u$ and $K_{[\bar b]}=K_1\sqcup\dots\sqcup K_{\bar b}$, $K_b=[k]^u$, with the data blocks $K_1,\dots,K_{4^u}$ arranged as a hypercube $[4k]^u\cong([4]\times[k])^u\cong K_{\rm data}$, and $s$ with $2^s\le4k$, so that $[2^s]^u\subseteq[4k]^u$. There is an absolute constant $C$ such that for every permutation $\pi:[2^s]^u\to[2^s]^u$ there is a circuit using gate set $\{\mathrm{Init}_Z,X_*,CCX_*\}\subseteq\mathcal G$ with transversal structure (Lemma 6.11) that permutes the qudits in $[2^s]^u$ by $\pi$ in time $O((su)^2)$. Qudits in $K_{[\bar b]}\setminus[2^s]^u$ may be acted upon arbitrarily.
--
--   **Formalization Note** The circuit acts on all of $K_{[\bar b]}$ (inputs = outputs = all qudits). "Permutes the qudits in $[2^s]^u$ by $\pi$, the others arbitrarily" is: for every operator $A$ on the qudits $[2^s]^u$ and $B$ on the remaining qudits, the output traced down to $[2^s]^u$ is $\mathrm{tr}(B)\,\pi(A)$ (`relabelSup π`). The hypercube arrangement is `hyperEmb` (block $(\lfloor x_i/k\rfloor)_i$ in base 4 among the first $4^u$ blocks, position $(x_i\bmod k)_i$).
--
--   Differences from the source:
--   - correction: π : [2^s]^u × [2^s]^u → π : [2^s]^u → [2^s]^u a permutation (Equiv.Perm); reason: typo (× for →): the claim speaks of a permutation π, and the proof applies Lemma 6.12 to a permutation of [2^s]^u ≅ [2]^{su}
--   - reading: time O(su)2 → T ≤ C (su)² with an absolute constant C > 0; reason: the exponent printed after the parenthesis; O(su)² and O((su)²) agree
--   - generalization: s = ⌈log₂ k⌉ + 1 (fixed in the proof of Lemma 6.11) → every s with 2^s ≤ 4k; reason: the proof's s satisfies 2k ≤ 2^s ≤ 4k (p. 70), so it is a special case; the argument only uses [2^s]^u ⊆ [4k]^u
--   - reading: the proof context of Lemma 6.11 (u ≥ 4, the fixed isomorphism [4k]^u ≅ ([4] × [k])^u ≅ K_data) → hypothesis 4 ≤ u and the explicit arrangement hyperEmb; reason: the claim is stated inside that proof; the paper leaves the isomorphism unspecified ('a fixed isomorphism'), and hyperEmb is one such
--   - reading: permutes the qudits in [2^s]^u by π; qudits in K_[b̄] ∖ [2^s]^u may be acted upon arbitrarily → for all A on [2^s]^u and B on the rest: tr_rest Q(A ⊗ B) = tr(B) · π(A); reason: the reduced action on [2^s]^u is the permutation, with no claim on the other qudits
--   - encoding: a quantum circuit Q using space |N'| and time T → existential finite qudit type N', postselection coordinates M, time T : ℕ and Q : Circuit F N' I O M T; space is Fintype.card N'; reason: Lean convention for 'there is a circuit' (as in missions I-IV)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Claim 6.14, p. 70

import Mathlib
import Definitions.hex_dc.hex_7a.Def_AdvFTQC_LargeAlphabet_Compilation

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-- **Claim 6.14** (in the proof of Lemma 6.11; arXiv:2608.16857v2, p. 70). There is an absolute
constant `C` such that the following holds. Let `u ≥ 4`, `k ∈ ℕ`, `b̄ = 2 · 4^u` and the qudits
`K_{[b̄]} = K_1 ⊔ ⋯ ⊔ K_{b̄}`, `K_b = [k]^u`, with the data blocks `K_1, …, K_{4^u}` arranged as a
hypercube `[4k]^u ≅ ([4] × [k])^u ≅ K_data`, and let `s` satisfy `2^s ≤ 4k` (in the paper
`s = ⌈log₂ k⌉ + 1`), so that `[2^s]^u ⊆ [4k]^u`. Then for every permutation
`π : [2^s]^u → [2^s]^u` there is a circuit on `K_{[b̄]}` using gate set `{Init_Z, X*, CCX*} ⊆ G` with
transversal structure (Lemma 6.11) and time `T ≤ C (su)²` that permutes the qudits in `[2^s]^u` by
`π`: for every operator `A` on the qudits `[2^s]^u` and `B` on the other qudits, the output reduced
to `[2^s]^u` is `tr(B) · π(A)`. Qudits in `K_{[b̄]} ∖ [2^s]^u` may be acted upon arbitrarily. -/
theorem claim_6_14 : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (u k s : ℕ), 4 ≤ u →
      ∀ (h : 2 ^ s ≤ 4 * k) (π : Equiv.Perm (Fin u → Fin (2 ^ s))),
      ∃ (T : ℕ) (Q : Circuit F (Lg u k) (Lg u k) (Lg u k) Empty T),
        Q.inE = Function.Embedding.refl _ ∧ Q.outE = Function.Embedding.refl _ ∧
        Q.UsesGateSet IsInitZXCCX ∧ Q.HasTransversalStructure ∧
        (T : ℝ) ≤ C * ((s : ℝ) * u) ^ 2 ∧
        ∀ (A : Op F (Fin u → Fin (2 ^ s))) (B : Op F {v // v ∉ Set.range (hyperEmb (u := u) h)}),
          ptraceTo (hyperEmb h) (Q.postRun (fun _ => 1) (joinOp (hyperEmb h) A B)) =
            B.trace • relabelSup π A := by sorry

end AdvFTQC.LargeAlphabet
