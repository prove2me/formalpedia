-- Prove2me | Theorems.hex_88.hex_46.Thm_MPCRO_eavesdrop
-- name    : MPCRO.eavesdrop
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:54:40.167154+00:00
-- url     : https://prove2.me/theorems/8846ab27-20fa-51f4-bf0a-6fcc87a9bb0f
-- title:
--   Eavesdropping across a cut
-- statement:
--   **Eavesdropping across a cut (Lemmas 5.2 and 5.4).** There is a constant $C$ such that the following holds. Let $P$ be an $n$-party protocol making at most $Q$ queries, $\varepsilon$-correct for $f$ and $\delta$-private for a set $S$ against $C(Q+1)^2$-query adversaries. Let $c \notin S$ and let $x(D, i)$, for $D \in \{0,1\}^N$ and $i\in[N]$, be inputs such that the inputs and outputs of $S$ do not depend on $i$, the inputs outside $S$ do not depend on $D$, and $D_i$ is a function of $i$ and $c$'s output. Then for every $i_0$ there is an eavesdropper $E$ making at most $C(Q+1)^2$ queries that sees only $(r_a)_{a\in S}$ and the cut transcript of a run on $x(D,i_0)$, and for every $i$
--   $$\Pr_{D,\,\omega}\big[E_i = D_i\big] \;\ge\; 1 - 2\varepsilon - 4\delta - \tfrac1{100}.$$
-- source:
--   Hoover, Persiano, Yeo, "On the (Quantum) Communication Complexity of Secure MPC from a Random Oracle", arXiv:2611.04052, Lemmas 5.2 and 5.4 (generalized to cuts of n-party protocols as used in Theorems 5.7, 5.8)

import Definitions.hex_0e.hex_2b.Def_MPCRO

namespace MPCRO

open PIRLB (OComp prob)

theorem eavesdrop : ∃ C : ℕ, ∀ {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {In Out : Fin n → Type} (P : Protocol n X ℓ In Out) (f : (∀ a, In a) → ∀ a, Out a)
    (S : Finset (Fin n)) (c : Fin n), c ∉ S →
    ∀ (N : ℕ) (x : (Fin N → Bool) → Fin N → ∀ a, In a) (dec : Fin N → Out c → Bool),
    (∀ D i i', ∀ a ∈ S, x D i a = x D i' a) →
    (∀ D D' i, ∀ a ∉ S, x D i a = x D' i a) →
    (∀ D i i', ∀ a ∈ S, f (x D i) a = f (x D i') a) →
    (∀ D i, dec i (f (x D i) c) = D i) →
    ∀ (Q : ℕ) (ε δ : ℝ), P.QueryBound Q → P.Correct f ε →
    P.CutPrivateFor f S δ (C * (Q + 1) ^ 2) → ∀ i₀ : Fin N,
    ∃ E : Fin N → (Fin n → Option P.Corr) → Transcript n → OComp X (KAQROM.Bits ℓ) Bool,
      (∀ i r τ, (E i r τ).QueryBounded (C * (Q + 1) ^ 2)) ∧
      ∀ i, 1 - 2 * ε - 4 * δ - 1 / 100 ≤
        prob fun p : (Fin N → Bool) × P.Coins =>
          (E i (P.corrOn S (P.corr p.2)) (cut S (P.trans (x p.1 i₀) p.2))).eval p.2.1
            = p.1 i := by
  sorry

end MPCRO
