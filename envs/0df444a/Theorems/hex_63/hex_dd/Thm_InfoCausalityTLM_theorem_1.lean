-- Prove2me | Theorems.hex_63.hex_dd.Thm_InfoCausalityTLM_theorem_1
-- name    : InfoCausalityTLM.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:09.129278+00:00
-- url     : https://prove2.me/theorems/63dd2b89-1f26-5e1f-a9cd-42b69fcba97b
-- title:
--   Theorem 1 — generalized information causality implies the Tsirelson–Landau–Masanes criterion
-- statement:
--   Let $P$ be a non-signaling box of the simplest Bell scenario with non-deterministic marginals ($|\langle a_x\rangle|<1$, $|\langle b_y\rangle|<1$). Suppose $P$ satisfies generalized information causality (2) for every protocol of the parity family: for every input correlation $\varepsilon\in[-1,1]$ and every classical channel from Alice's record $(x_0,x_1,a)$ to a bit $m'$,
--   $I(x_0;m',b\mid y=0)+I(x_1;m',b\mid y=1,x_0)\le I(m;m')$. Then $P$ satisfies the Tsirelson–Landau–Masanes criterion: for every $(x',y')\in\{0,1\}^2$,
--
--   $$
--   \Big|\sum_{x,y}\arcsin D_{x,y}-2\arcsin D_{x',y'}\Big|\le\pi ;
--   $$
--
--   in particular (pattern $(1,1)$) Eq. (3), $|\arcsin D_{0,0}+\arcsin D_{0,1}+\arcsin D_{1,0}-\arcsin D_{1,1}|\le\pi$.
--
--   Differences from the source:
--   - reading: "Generalized information causality characterizes the set of quantum correlations … Specifically, it implies the Tsirelson-Landau-Masanes criterion" → the implication generalized IC ⟹ TLM criterion; reason: the "Specifically" sentence is what the paper proves; that quantum boxes satisfy generalized IC and that TLM characterizes quantum correlators (for vanishing marginals) are quoted from [3, 20] and [4, 14, 15]
--   - generalization: the generalized information causality principle → its instances for the parity protocol family (`ParityGIC`); reason: a weaker hypothesis, implied by the principle, so the Lean statement implies the source's
--   - generalization: Eq. (3) → all four sign patterns of the TLM criterion; reason: contains Eq. (3) as the pattern $(1,1)$
--   - encoding: the paper's "for nonzero local marginals" → hypothesis $|\langle a_x\rangle|<1$, $|\langle b_y\rangle|<1$; reason: nondegeneracy condition that excludes only the boxes where $D_{x,y}$ (4) is undefined
--   - encoding: Shannon mutual information → finite-law entropies in bits; reason: (2) is invariant under the base of the logarithm
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Theorem 1, p. 2

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol

namespace InfoCausalityTLM

/-- Gachechiladze and Miklin, arXiv:2609.10508v1, Theorem 1, p. 2: generalized information
causality implies the Tsirelson–Landau–Masanes criterion. Every binary non-signaling box with
non-deterministic marginals that satisfies generalized IC (2) for every protocol of the parity
family (every `ε ∈ [−1, 1]`, every binary-output channel on Alice's record) satisfies
`|∑_{x,y} arcsin D_{x,y} − 2 arcsin D_{x',y'}| ≤ π` for every `(x', y')`; the pattern `(1, 1)` is
Eq. (3). -/
theorem theorem_1 (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (hGIC : ParityGIC P) : TLMCriterion P := by sorry

end InfoCausalityTLM
