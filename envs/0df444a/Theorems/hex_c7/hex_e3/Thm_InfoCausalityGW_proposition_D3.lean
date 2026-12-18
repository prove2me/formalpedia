-- Prove2me | Theorems.hex_c7.hex_e3.Thm_InfoCausalityGW_proposition_D3
-- name    : InfoCausalityGW.proposition_D3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:48.54981+00:00
-- url     : https://prove2.me/theorems/c7e396d8-1d1e-5764-816d-b29702a134c4
-- title:
--   Proposition D3 — IC with redundant information (D10) for resources from S(3,2)
-- statement:
--   Every protocol using $c$ independent resources from $S(3,2)$ satisfies $I(R:G_s)+I(R:G_{s'})-I_{red}(R;G_s,G_{s'})\le I(M:M')$ (D10) for all questions $s,s'$ (any database length and law), with $I_{red}$ computed from the laws of $(R,G_s)$ and $(R,G_{s'})$.
--
--   Differences from the source:
--   - encoding: min_{v ∈ C2} D_KL(p(R|G1=g) ‖ v) → sInf over v ∈ C2 with supp v ⊇ supp p(R|G1=g); reason: outside that set the divergence is +∞; the set contains p(R) and the infimum is attained, so it is the minimum
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
-- source:
--   arXiv:2610.06604v1, Proposition D3, p. 26

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples
import Definitions.hex_52.hex_2b.Def_InfoCausalityGW_Ired

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Proposition D3** (Generalisation of Theorem 4 to IC from [14]; arXiv:2610.06604v1, p. 26).
Every protocol using `c` independent resources from `S(3,2)` satisfies
`I(R : G_s) + I(R : G_{s'}) − I_red(R; G_s, G_{s'}) ≤ I(M : M')` (D10) for all questions `s, s'`,
with `I_red` computed from the laws of `(R, G_s)` and `(R, G_{s'})` (D7)–(D8). -/
theorem proposition_D3 (c : ℕ) (boxes : Fin c → Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2))
    (hboxes : ∀ i, boxes i ∈ S32) (n k d d' : ℕ) (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : Protocol n k c d d' (Fin 3) (Fin 3) (Fin 2) (Fin 2)) (hπ : π.IsValid) (s s' : Fin n) :
    mi (genLaw boxes pR π s) (fun ω => ω.2.2.1)
        (fun ω => π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1) +
      mi (genLaw boxes pR π s') (fun ω => ω.2.2.1)
        (fun ω => π.guess ω.2.1 s' ω.2.2.2.2.2 ω.2.2.2.2.1) -
      Ired (law (genLaw boxes pR π s) fun ω => (ω.2.2.1, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1))
        (law (genLaw boxes pR π s') fun ω => (ω.2.2.1, π.guess ω.2.1 s' ω.2.2.2.2.2 ω.2.2.2.2.1)) ≤
    msgMI boxes pR π := by sorry

end InfoCausalityGW
