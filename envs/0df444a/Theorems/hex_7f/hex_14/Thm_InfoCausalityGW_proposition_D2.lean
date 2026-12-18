-- Prove2me | Theorems.hex_7f.hex_14.Thm_InfoCausalityGW_proposition_D2
-- name    : InfoCausalityGW.proposition_D2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:40.648833+00:00
-- url     : https://prove2.me/theorems/7f1465a4-a9f9-5faf-8dda-cb071f971283
-- title:
--   Proposition D2 — IC in the Pollyceno et al. form (D5) for resources from S(3,2), both orderings
-- statement:
--   Every protocol using $c$ independent resources from $S(3,2)$ and a two-entry database satisfies
--   $$I(R_0:M',G_s)+I(R_1:R_0,M',G_{s'})\le I(M:M')+I(R_0:R_1)\quad(D5)$$
--   for all Bob questions $s,s'$, and the same inequality with $R_0$ and $R_1$ interchanged.
--
--   Differences from the source:
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
-- source:
--   arXiv:2610.06604v1, Proposition D2, p. 25

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Proposition D2** (Generalisation of Theorem 4 to IC from [15]; arXiv:2610.06604v1, p. 25).
Every protocol using `c` independent resources from `S(3,2)` and a two-entry database satisfies
`I(R_0 : M', G_s) + I(R_1 : R_0, M', G_{s'}) ≤ I(M : M') + I(R_0 : R_1)` (D5) for all Bob
questions `s, s'`; the same holds with `R_0` and `R_1` interchanged. -/
theorem proposition_D2 (c : ℕ) (boxes : Fin c → Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2))
    (hboxes : ∀ i, boxes i ∈ S32) (k d d' : ℕ) (pR : (Fin 2 → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : Protocol 2 k c d d' (Fin 3) (Fin 3) (Fin 2) (Fin 2)) (hπ : π.IsValid) (s s' : Fin 2) :
    mi (genLaw boxes pR π s) (fun ω => ω.2.2.1 0)
        (fun ω => (ω.2.2.2.2.2, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1)) +
      mi (genLaw boxes pR π s') (fun ω => ω.2.2.1 1)
        (fun ω => (ω.2.2.1 0, ω.2.2.2.2.2, π.guess ω.2.1 s' ω.2.2.2.2.2 ω.2.2.2.2.1)) ≤
      msgMI boxes pR π + mi pR (fun r => r 0) (fun r => r 1) ∧
    mi (genLaw boxes pR π s) (fun ω => ω.2.2.1 1)
        (fun ω => (ω.2.2.2.2.2, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1)) +
      mi (genLaw boxes pR π s') (fun ω => ω.2.2.1 0)
        (fun ω => (ω.2.2.1 1, ω.2.2.2.2.2, π.guess ω.2.1 s' ω.2.2.2.2.2 ω.2.2.2.2.1)) ≤
      msgMI boxes pR π + mi pR (fun r => r 1) (fun r => r 0) := by sorry

end InfoCausalityGW
