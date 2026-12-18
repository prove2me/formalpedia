-- Prove2me | Theorems.hex_b9.hex_af.Thm_CongruencyTU_lemma_54_extremes
-- name    : CongruencyTU.lemma_54_extremes
-- status  : Open
-- author  : @joaobasso
-- created : 2026-12-18T06:29:18.485341+00:00
-- url     : https://prove2.me/theorems/b9afa683-1b0a-58c8-ab25-8a1ba6f6dde3
-- title:
--   Lemma 54 (algorithmic core): tight extremes of $\alpha$, $\beta$, $\alpha+\beta$ over $\Pi_{\text{narrowed}}$
-- statement:
--   **Algorithmic core of Lemma 54** (Nägele–Santiago–Zenklusen, *Congruency-Constrained TU Problems Beyond the Bimodular Case*, arXiv:2109.03148v3, p.37).
--
--   Setup as in Lemma 54: $F$ is a valid R-CCTUF problem of form (1), and $\ell, u \in \mathbb{Z}^3$ are bounds with the guarantee of Lemma 16 (`Lemma16Bounds`). Index $0$ is $\alpha+\beta$, index $1$ is $\alpha$, index $2$ is $\beta$; write $c_0(\alpha,\beta)=\alpha+\beta$, $c_1(\alpha,\beta)=\alpha$, $c_2(\alpha,\beta)=\beta$. Let
--   $$\Pi_{\text{narrowed}} = \Pi \cap \{(\alpha,\beta) : \ell_0 \le \alpha+\beta \le u_0,\ \ell_1 \le \alpha \le u_1,\ \ell_2 \le \beta \le u_2\},$$
--   where $\Pi$ is the set of $(\alpha,\beta)\in\mathbb{Z}^2$ for which the relaxations of both the A-problem and the B-problem are feasible.
--
--   **Claim.** There is one deterministic, strongly polynomial program (in the `CongruencyTU` machine model) which, on input $\mathrm{enc}(F) \mathbin{+\!\!+} \ell \mathbin{+\!\!+} u$, halts within the polynomial bounds and outputs $\ell' \mathbin{+\!\!+} u'$ with $\ell', u' \in \mathbb{Z}^3$, such that either
--
--   1. $\Pi_{\text{narrowed}} = \emptyset$, the hexagon $\{\ell'_0 \le \alpha+\beta \le u'_0,\ \ell'_1\le\alpha\le u'_1,\ \ell'_2\le\beta\le u'_2\}$ is empty as well, and $u'_i - \ell'_i \le m - |R|$ for all $i$; or
--   2. for every $i \in \{0,1,2\}$, $\ell'_i = \min_{z \in \Pi_{\text{narrowed}}} c_i(z)$ and $u'_i = \max_{z\in\Pi_{\text{narrowed}}} c_i(z)$, with both extremes attained on $\Pi_{\text{narrowed}}$.
--
--   In words: the program computes the six tight extreme values of $\alpha$, $\beta$ and $\alpha+\beta$ over $\Pi_{\text{narrowed}}$, or reports emptiness. Each extreme is an integer linear optimization over the integer points of the TU relaxation of (1) intersected with the hexagon of Lemma 16, which is bounded.
--
--   **Role.** This is exactly the computational content of Lemma 54. The structural content, that $\Pi_{\text{narrowed}}$ *equals* the hexagon of these extremes, follows from the Averaging Lemma 57 and is proved in the reduction of Lemma 54 to this statement.
-- source:
--   Nägele, Santiago, Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, arXiv:2109.03148v3, p.37 (PDF p.38), Lemma 54 and the setup (21) on pp.36-37; computational part of Lemma 54.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern

namespace CongruencyTU

theorem lemma_54_extremes :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ (F : Form1) (ℓ u : Fin 3 → ℤ),
      F.Valid → F.Lemma16Bounds ℓ u →
      DetRunOK P (F.enc ++ encVec ℓ ++ encVec u) p q ∧
      ∃ ℓ' u' : Fin 3 → ℤ, detOut P (F.enc ++ encVec ℓ ++ encVec u) p = encVec ℓ' ++ encVec u' ∧
        ((F.narrowed ℓ u = ∅ ∧ hexagon ℓ' u' = ∅ ∧ ∀ i, u' i - ℓ' i ≤ (F.m : ℤ) - F.R.card) ∨
          ∀ i : Fin 3,
            (∀ z ∈ F.narrowed ℓ u, ℓ' i ≤ ![z.1 + z.2, z.1, z.2] i ∧ ![z.1 + z.2, z.1, z.2] i ≤ u' i) ∧
            (∃ z ∈ F.narrowed ℓ u, ![z.1 + z.2, z.1, z.2] i = ℓ' i) ∧
            (∃ z ∈ F.narrowed ℓ u, ![z.1 + z.2, z.1, z.2] i = u' i)) := by sorry

end CongruencyTU
