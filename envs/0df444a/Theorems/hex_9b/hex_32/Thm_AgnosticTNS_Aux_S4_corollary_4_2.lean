-- Prove2me | Theorems.hex_9b.hex_32.Thm_AgnosticTNS_Aux_S4_corollary_4_2
-- name    : AgnosticTNS.Aux.S4.corollary_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:31.207231+00:00
-- url     : https://prove2.me/theorems/9b32c3a1-abc2-509c-9f68-f0f3e1e96780
-- title:
--   Corollary 4.2: disentangling $|S|-\lceil\sum_{e\in\mathrm{cut}(S)}\log_d w(e)\rceil$ qudits from a TN cut
-- statement:
--   This is Corollary 4.2 (disentangling from a TN cut).
--
--   Let $n\ge1$, $d\ge2$, let $G=([n],E)$ be a graph and $S\subseteq[n]$, and write $\mathrm{cut}_G(S)$ for the set of edges with exactly one endpoint in $S$.
--
--   1. For every weight function $w:E\to\mathbb N$ and every $|\psi\rangle\in S_d(G,w)$ there is a unitary supported on $S$ that disentangles at least
--   $$
--   \max\Big\{|S|-\Big\lceil\sum_{e\in\mathrm{cut}_G(S)}\log_d w(e)\Big\rceil,\ 0\Big\}
--   $$
--   qudits in $S$ for $|\psi\rangle$ (Eq. (4.9)).
--   2. In particular, for every $\chi$ and every state in $S_d(G,\chi)$ one can disentangle at least
--   $$
--   \max\big\{|S|-\lceil|\mathrm{cut}_G(S)|\log_d\chi\rceil,\ 0\big\}
--   $$
--   qudits in $S$ (Eq. (4.10)).
--
--   Here a unitary $U$ on the qudits of $S$ disentangles $A\subseteq S$ for $|\psi\rangle$ when $(U\otimes I_{[n]\setminus S})|\psi\rangle=|0^{|A|}\rangle_A\otimes|\nu\rangle$ for a state $|\nu\rangle$ on $[n]\setminus A$, which is Eq. (4.2) for $\rho=|\psi\rangle\langle\psi|$. The corollary combines the cut rank bound of Claim 2.2 with the exact disentangling of Claim 4.1, and it is the source of the smaller residual subsystems used by the realisable learner of Section 4.
--
--   **Formalization Note** $S_d(G,w)$ is `TNS d G w` (normalised states) and $S_d(G,\chi)$ is `TNSchi d G χ`. Disentangling is in the vector form of Claim 4.1 (`AgnosticTNS.Aux.S4.claim_4_1`): the conclusion exhibits a set $A\subseteq S$ of exactly the stated size, a unitary $U$, and a unit vector $\nu$ such that `embedOp S U *ᵥ ψ` vanishes off the configurations that are $0$ on $A$ and equals $\nu$ there. $\log_d$ is `Real.logb d` (with $\log_d 0=0$), the ceilings are `⌈·⌉₊`, and the truncated subtraction on $\mathbb N$ is the maximum with $0$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States, STOC 2027 submission #1106 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1106.pdf), p. 29, Corollary 4.2, Eqs. (4.9)–(4.12)

import Mathlib
import Definitions.hex_7e.hex_77.Def_AgnosticTNS_embedOp
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
import Definitions.hex_02.hex_c6.Def_AgnosticTNS_TNS
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
open Matrix

namespace AgnosticTNS.Aux.S4
theorem corollary_4_2 {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    (∀ (w : G.edgeSet → ℕ) (ψ : (Fin n → Fin d) → ℂ), ψ ∈ TNS d G w →
      ∃ A ⊆ S, A.card = S.card - ⌈∑ e ∈ cut G S, Real.logb d (w e)⌉₊ ∧
      ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ, ∃ ν : ({i // i ∉ A} → Fin d) → ℂ,
        ∑ z, ‖ν z‖ ^ 2 = 1 ∧
        ∀ x, (embedOp S U *ᵥ ψ) x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0) ∧
    ∀ (χ : ℕ) (ψ : (Fin n → Fin d) → ℂ), ψ ∈ TNSchi d G χ →
      ∃ A ⊆ S, A.card = S.card - ⌈((cut G S).card : ℝ) * Real.logb d χ⌉₊ ∧
      ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ, ∃ ν : ({i // i ∉ A} → Fin d) → ℂ,
        ∑ z, ‖ν z‖ ^ 2 = 1 ∧
        ∀ x, (embedOp S U *ᵥ ψ) x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0 := by sorry
end AgnosticTNS.Aux.S4
