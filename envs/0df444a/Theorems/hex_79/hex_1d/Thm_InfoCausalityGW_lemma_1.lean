-- Prove2me | Theorems.hex_79.hex_1d.Thm_InfoCausalityGW_lemma_1
-- name    : InfoCausalityGW.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:00.139404+00:00
-- url     : https://prove2.me/theorems/791d615d-64f0-5ed4-95ca-48db4b6b2247
-- title:
--   Lemma 1 — I_+(R → M′, B̃) ≤ I(R, A : M′) after the message (27)
-- statement:
--   Let $Q_B$ be a non-signalling $B$-side extension of $P$ with $n+1$ ghosts $\tilde B=(B_0,\dots,B_n)$ (marginal condition (4)). For any deterministic single-copy protocol ($x=f_X(r)$, channel $p(m'|r,a)$) on a database of $n+1$ arbitrarily correlated entries, the state (24) after the message is received gives
--   $$I_+(R\to M',\tilde B)\le I(R,A:M').\quad(27)$$
--
--   Differences from the source:
--   - generalization: P ∈ GW_n with its extension Q_B (Definition 1, symmetric) → any non-signalling extension Q_B of P on Bob's side satisfying (4); no symmetry, no Q_A; reason: the proof uses only that Q_B is a non-signalling extension; every Q_B of Definition 1 is one
--   - encoding: ω_{RAM′B̃} = Σ p(r) pA(a|x_r) p(m′|r,a) ω^{a|x_r}_{B̃} (24) → ghostState r m′ = Σ_a p(r) p(m′|r,a) q_B(a, · | x_r, ·), A discarded; reason: pA(a|x) ω^{a|x}_{B̃} = q_B(a, ·|x, ·) by (23), (25); the entropies use the state with A discarded as in (26)
--   - generalization: the (m, m, d, d) Bell scenario (p. 2; restricted "for ease of presentation", p. 3) → any finite scenario (IA, IB, OA, OB), allowing mA ≠ mB and dA ≠ dB; reason: specializes to the source with IA = IB = Fin m, OA = OB = Fin d; the paper notes the results should hold in every (mA, mB, dA, dB) scenario (p. 3)
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
-- source:
--   arXiv:2610.06604v1, Lemma 1, p. 6

import Mathlib
import Definitions.hex_1c.hex_f7.Def_InfoCausalityGW_Boxworld

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Lemma 1** (arXiv:2610.06604v1, Eq. (27), p. 6). Let `QB` be a non-signalling `B`-side
extension of `P` with `n + 1` ghosts `B̃ = (B_0, …, B_n)` (as in Definition 1, symmetry not
needed). For any deterministic single-copy protocol on a database of `n + 1` correlated entries,
the state after the message is received gives `I+(R → M', B̃) ≤ I(R, A : M')`. -/
theorem lemma_1 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (n k d' : ℕ) (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsMultiNS QB) (hext : IsExtensionOf QB P.swap)
    (pR : (Fin (n + 1) → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (hπ : π.IsValid) :
    IplusGhost pR π QB ≤
      mi (singleAliceLaw P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := by sorry

end InfoCausalityGW
