-- Prove2me | Theorems.hex_73.hex_8b.Thm_InfoCausalityGW_theorem_3
-- name    : InfoCausalityGW.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:46.72757+00:00
-- url     : https://prove2.me/theorems/738b2d72-bc19-5304-9fb2-208873afed56
-- title:
--   Theorem 3 — multi-copy contraction criterion: IC for any number of copies, P ∈ IC_∞
-- statement:
--   Let $P$ satisfy the hypotheses of Theorem 2. Then for every database length $n$ and every $c\ge1$, every deterministic adaptive protocol using $c$ independent copies of $P$ satisfies $\sum_{s=0}^{n-1}I(R_s:G_s|R_{<s})\le I(R,A:M')$ (60), $A=(A_1,\dots,A_c)$, and the same holds with $(M',G_s)$ in place of $G_s$. In particular, $P\in IC_\infty$ (every $n$, any number of copies, every protocol, right side $I(R,X,A:M')$).
--
--   Differences from the source:
--   - reading: right-hand side I(R, A : M') (Eqs. (36), (53), (60)) → stated for deterministic protocols (SatisfiesIC_det, DetProtocol, SingleProtocol); reason: the paper derives these from the deterministic reduction (Sec. III C, (21)); for randomized protocols the right side must be I(R, X, A : M') (a private coin X with a PR box breaks I(R, A : M'))
--   - encoding: deterministic adaptive protocol (Eqs. (19)-(20), (61)) with channel p(m'|r,a) → DetProtocol: decision trees (list of past outcomes ↦ next box and input) for Alice (per r) and Bob (per s, m'), each box measured once, guess f_G(s, m', b), stochastic chan r a m'; law (61); right side computed in Alice's side law p(r) p(m'|r,a) ∏ pA(a_j|x_j); reason: Eq. (20) choices are functions of the outcomes so far; measuring an unused box and ignoring it is no restriction; Alice's side law is the marginal of (61) for non-signalling boxes
--   - reading: P ∈ IC_n: copies of P satisfy Eq. (2), Σ_s I(R_s : G_s) ≤ I(R, X, A : M'), independent uniform database → the correlated-input form (22) Σ_s I(R_s : G_s | R_{<s}) ≤ I(R, X, A : M') for every database law, general protocols; reason: Sec. IV: "by the IC inequality we will refer to Eq. (22)"; for independent entries it implies Eq. (2), so the Lean membership is the paper's (stronger) reading
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - generalization: the (m, m, d, d) Bell scenario (p. 2; restricted "for ease of presentation", p. 3) → any finite scenario (IA, IB, OA, OB), allowing mA ≠ mB and dA ≠ dB; reason: specializes to the source with IA = IB = Fin m, OA = OB = Fin d; the paper notes the results should hold in every (mA, mB, dA, dB) scenario (p. 3)
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: D_KL(q‖p) = Σ q log(q/p) → klDiv with log₂ and the convention log(x/0) read as 0; reason: used only where supp q ⊆ supp p, where it is the divergence; homogeneous in the base
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Theorem 3, p. 10

import Mathlib
import Definitions.hex_4e.hex_93.Def_InfoCausalityGW_Contraction
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Theorem 3** (Multi-copy contraction criterion; arXiv:2610.06604v1, p. 10). Let `P` satisfy
the hypotheses of Theorem 2. Then for every database length `n` and every `c ≥ 1`, every
deterministic adaptive protocol using `c` independent copies of `P` satisfies
`∑_{s=0}^{n−1} I(R_s : G_s | R_{<s}) ≤ I(R, A : M')` (60), `A = (A_1, …, A_c)`; the same holds with
`(M', G_s)` in place of `G_s`. In particular, `P ∈ IC_∞`. -/
theorem theorem_3 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (P : Behavior IA IB OA OB) (hP : ContractionCriterion P) :
    (∀ n c : ℕ, 1 ≤ c →
      SatisfiesIC_det n (fun _ : Fin c => P) ∧ SatisfiesIC_MG_det n (fun _ : Fin c => P)) ∧
    ∀ n : ℕ, InIC n P := by sorry

end InfoCausalityGW
