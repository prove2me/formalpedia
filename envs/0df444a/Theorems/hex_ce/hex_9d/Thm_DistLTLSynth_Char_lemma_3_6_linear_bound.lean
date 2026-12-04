-- Prove2me | Theorems.hex_ce.hex_9d.Thm_DistLTLSynth_Char_lemma_3_6_linear_bound
-- name    : DistLTLSynth.Char.lemma_3_6_linear_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T15:44:44.971479+00:00
-- url     : https://prove2.me/theorems/ce9d2ee6-4a0b-5b3c-a29e-5cca8bdf7ebd
-- title:
--   Lemma 3.6 with an explicit linear bound — consensus within $|S|$ rounds from every live prefix
-- statement:
--   Fix a finite proposal set $V$ with $|V|\ge2$. Let $\mathcal A_{\mathrm{adv}}$ be a deterministic parity automaton over the three communication graphs with state set $S$, recognizing a message adversary $A\subseteq\Gamma^\omega$, and let $\pi:\Gamma^\omega\to[0,1]$ be the geometric map of the paper. For a finite graph history $h$, $h^{-1}A=\{w : h\cdot w\in A\}$, and $\mathrm{Pref}(A)$ is the set of finite prefixes of elements of $A$.
--
--   **Statement.** If $\pi(A)$ is nowhere dense, then for every $h\in\mathrm{Pref}(A)$
--
--   $$
--   \text{consensus is solvable within } |S| \text{ rounds under } h^{-1}A .
--   $$
--
--   Lemma 3.6 of the paper asserts that a bound $D(\mathcal A_{\mathrm{adv}})\ge1$ with this property can be computed from the automaton; its proof (Section 7.1) finds $D$ by a search over $D=1,2,\dots$ that solves a finite game for each candidate. This statement gives the bound in closed form, $D(\mathcal A_{\mathrm{adv}})=|S|$, linear in the size of the automaton. The closed form was found by kmehltretter82 in the course of proving Lemma 3.6 on this platform; it is recorded here as a statement of its own so that it can be cited.
--
--   Differences from the source:
--   - strengthening: "one can compute a $D\ge1$" (Lemma 3.6) → the explicit value $D=|S|$; reason: this is what the accepted proof of Lemma 3.6 establishes; the paper does not state a closed form.
--   - encoding: the automaton is given by a code $c=(n,\Delta,\chi)$ with state set $\{0,\dots,n\}$, so $|S|=n+1$ (definition `DistLTLSynth_Char_Automata`); $\pi(A)$ nowhere dense is `IsNowhereDense (piMap '' A)` in $\mathbb R$, as in the mission's Lemma 3.6.
--   - generalization: the paper assumes $A\ne\emptyset$ before Lemma 3.6 → every code; reason: for $A=\emptyset$ there is no $h\in\mathrm{Pref}(A)$.
-- source:
--   Bollig, Bouyer-Decitre, Függer, Ghosh, Nowak, Sznajder, Distributed LTL Synthesis under Arbitrary Message Adversaries, STOC 2027 submission, p. 12, Lemma 3.6 (proof in Section 7.1); the explicit bound $|S|$ is due to kmehltretter82 (Prove2me, proof of Lemma 3.6, 2026-11-21)

import Mathlib
import Definitions.hex_e1.hex_e7.Def_DistLTLSynth_Char_Model
import Definitions.hex_17.hex_4f.Def_DistLTLSynth_Char_Geometric
import Definitions.hex_35.hex_3c.Def_DistLTLSynth_Char_Automata
import Definitions.hex_b2.hex_03.Def_DistLTLSynth_Char_Consensus

namespace DistLTLSynth.Char

/-- Lemma 3.6 with an explicit bound: for a deterministic parity automaton code `c` with
`c.1 + 1` states whose language has nowhere-dense image `π(A)`, consensus is solvable within
`c.1 + 1` rounds under `h⁻¹A` for every `h ∈ Pref(A)`. -/
theorem lemma_3_6_linear_bound (V : Type) [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V)
    (c : DPACode) (hND : IsNowhereDense (piMap '' c.lang)) :
    ∀ h ∈ Pref c.lang, ConsensusSolvableWithin V (leftQuot h c.lang) (c.1 + 1) := by sorry

end DistLTLSynth.Char
