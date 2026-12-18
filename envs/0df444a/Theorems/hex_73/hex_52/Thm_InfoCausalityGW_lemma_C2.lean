-- Prove2me | Theorems.hex_73.hex_52.Thm_InfoCausalityGW_lemma_C2
-- name    : InfoCausalityGW.lemma_C2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:40.895658+00:00
-- url     : https://prove2.me/theorems/73527494-0e5d-555c-96e3-49a268a284f0
-- title:
--   Lemma C2 — local simulation of deterministic boxes with the same deficit
-- statement:
--   Let a tuple of $c$ boxes consist of local deterministic boxes $D_i(a,b|x,y)=\delta_{a,\alpha_i(x)}\delta_{b,\beta_i(y)}$ at the positions of a set $D$ of $k<c$ indices and of copies of a non-signalling behaviour $Q$ elsewhere. Every deterministic protocol on this tuple is equivalent to a deterministic $(c-k)$-copy protocol on $Q^{\otimes(c-k)}$: for every question $s$ the joint law of $(R,M',G_s)$ is the same, and the IC deficit $\Delta$ is the same.
--
--   Differences from the source:
--   - generalization: the non-deterministic boxes are copies of P* → copies of any non-signalling behaviour Q; reason: the proof never uses the form of P*; it specializes to the source with Q = P* = P_{1/5}
--   - generalization: the (m, m, d, d) Bell scenario (p. 2; restricted "for ease of presentation", p. 3) → any finite scenario (IA, IB, OA, OB), allowing mA ≠ mB and dA ≠ dB; reason: specializes to the source with IA = IB = Fin m, OA = OB = Fin d; the paper notes the results should hold in every (mA, mB, dA, dB) scenario (p. 3)
--   - encoding: deterministic adaptive protocol (Eqs. (19)-(20), (61)) with channel p(m'|r,a) → DetProtocol: decision trees (list of past outcomes ↦ next box and input) for Alice (per r) and Bob (per s, m'), each box measured once, guess f_G(s, m', b), stochastic chan r a m'; law (61); right side computed in Alice's side law p(r) p(m'|r,a) ∏ pA(a_j|x_j); reason: Eq. (20) choices are functions of the outcomes so far; measuring an unused box and ignoring it is no restriction; Alice's side law is the marginal of (61) for non-signalling boxes
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
--   - reading: "equivalent to a deterministic (c − k)-copy protocol" → a valid deterministic protocol π' on Q^{⊗(c−k)} with, for every question s, the same joint law of (R, M', G_s) as π, and the same deficit Δ; reason: the proof (p. 24) shows the two protocols have the same joint distribution of (R, S, M', G), which is what "equivalent" means there
-- source:
--   arXiv:2610.06604v1, Lemma C2, p. 24

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Lemma C2** (arXiv:2610.06604v1, p. 24). Let the tuple of `c` boxes consist of local
deterministic boxes `D_i(a, b | x, y) = δ_{a, α_i(x)} δ_{b, β_i(y)}` at the positions of a set `D`
of `k < c` indices and copies of `Q` elsewhere. Every deterministic protocol on this tuple is
equivalent to a deterministic `(c − k)`-copy protocol on `Q^{⊗(c−k)}`: same joint law of
`(R, M', G_s)` for every question `s`, and the same IC deficit `Δ`. (The paper takes `Q = P*`.) -/
theorem lemma_C2 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (c : ℕ) (D : Finset (Fin c)) (hD : D.card < c) (α : Fin c → IA → OA) (β : Fin c → IB → OB)
    (Q : Behavior IA IB OA OB) (hQ : IsNonSignaling Q)
    (n k d' : ℕ) (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : DetProtocol n k c d' IA IB OA OB) (hπ : π.IsValid) :
    let boxes : Fin c → Behavior IA IB OA OB :=
      fun i => if i ∈ D then detBehavior (α i) (β i) else Q
    ∃ π' : DetProtocol n k (c - D.card) d' IA IB OA OB, π'.IsValid ∧
      (∀ s : Fin n,
        law (detLaw boxes pR π s) (fun ω => (ω.1, ω.2.2.2, π.guess s ω.2.2.2 ω.2.2.1)) =
          law (detLaw (fun _ => Q) pR π' s)
            (fun ω => (ω.1, ω.2.2.2, π'.guess s ω.2.2.2 ω.2.2.1))) ∧
      deficit boxes pR π = deficit (fun _ => Q) pR π' := by sorry

end InfoCausalityGW
