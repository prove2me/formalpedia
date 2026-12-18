-- Prove2me | Theorems.hex_73.hex_4c.Thm_InfoCausalityGW_theorem_2
-- name    : InfoCausalityGW.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:36.121114+00:00
-- url     : https://prove2.me/theorems/734cd951-4c23-5ed4-8ed3-1bf1977337d0
-- title:
--   Theorem 2 — contractivity criterion for single-copy IC, (52)-(53)
-- statement:
--   Let $P$ be a non-signalling behaviour with $p_A(a|x)>0$ for all $a,x$ and constants $\eta_{xy}\ge0$ satisfying (50) and (51) for every distribution $w$ of Alice's outcomes. Then for every deterministic single-copy protocol $\pi$ ($x=f_X(r)$, $y=f_Y(s,m')$, $g=f_G(s,m',b)$, channel $p(m'|r,a)$), every database length $n$ and arbitrarily correlated entries,
--   $$I(R:M')+\sum_yI(R:B_y|M')\le I(R,A:M')\quad(52),\qquad\sum_{s=0}^{n-1}I(R_s:G_s|R_{<s})\le I(R,A:M')\quad(53).$$
--   $B_y$ is Bob's outcome had he used input $y$, in the law $p(r)p(m'|r,a)p(a,b|f_X(r),y)$.
--
--   Differences from the source:
--   - reading: right-hand side I(R, A : M') (Eqs. (36), (53), (60)) → stated for deterministic protocols (SatisfiesIC_det, DetProtocol, SingleProtocol); reason: the paper derives these from the deterministic reduction (Sec. III C, (21)); for randomized protocols the right side must be I(R, X, A : M') (a private coin X with a PR box breaks I(R, A : M'))
--   - generalization: the (m, m, d, d) Bell scenario (p. 2; restricted "for ease of presentation", p. 3) → any finite scenario (IA, IB, OA, OB), allowing mA ≠ mB and dA ≠ dB; reason: specializes to the source with IA = IB = Fin m, OA = OB = Fin d; the paper notes the results should hold in every (mA, mB, dA, dB) scenario (p. 3)
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: D_KL(q‖p) = Σ q log(q/p) → klDiv with log₂ and the convention log(x/0) read as 0; reason: used only where supp q ⊆ supp p, where it is the divergence; homogeneous in the base
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Theorem 2, p. 9

import Mathlib
import Definitions.hex_4e.hex_93.Def_InfoCausalityGW_Contraction
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Theorem 2** (Contractivity criterion for information causality; arXiv:2610.06604v1, p. 9).
Let `P` be a non-signalling behaviour with `pA(a|x) > 0` and constants `η_xy ≥ 0` satisfying (50)
and (51). Then for every deterministic single-copy protocol, every database length `n` and every
(arbitrarily correlated) database law,
`I(R : M') + ∑_y I(R : B_y | M') ≤ I(R, A : M')` (52), and in turn
`∑_{s=0}^{n−1} I(R_s : G_s | R_{<s}) ≤ I(R, A : M')` (53). -/
theorem theorem_2 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (P : Behavior IA IB OA OB) (hP : ContractionCriterion P)
    (n k d' : ℕ) (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : SingleProtocol n k d' IA IB OA OB) (hπ : π.IsValid) :
    mi (singleAliceLaw P pR π) (fun ω => ω.1) (fun ω => ω.2.2) +
        ∑ y, cmi (singleLawAt P pR π y) (fun ω => ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) ≤
      mi (singleAliceLaw P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) ∧
    ∑ s, cmi (singleLaw P pR π s) (fun ω => ω.1 s) (fun ω => π.fG s ω.2.2.2 ω.2.2.1)
        (fun ω => prefixOf ω.1 s) ≤
      mi (singleAliceLaw P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := by sorry

end InfoCausalityGW
