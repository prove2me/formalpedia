-- Prove2me | Theorems.hex_84.hex_d7.Thm_CongruencyTU_lemma_54_extremes_of_tu
-- name    : CongruencyTU.lemma_54_extremes_of_tu
-- status  : Open
-- author  : @joaobasso
-- created : 2026-12-18T06:40:45.18534+00:00
-- url     : https://prove2.me/theorems/84d7f45b-7204-5951-a8ff-ef26c9d654f0
-- title:
--   Lemma 54 (algorithmic core) assuming the narrowed system is TU
-- statement:
--   **Lemma 54, algorithmic core, given total unimodularity of the narrowed system.**
--
--   This is the statement `CongruencyTU.lemma_54_extremes`, with one extra hypothesis: the matrix
--   $$N = \begin{pmatrix} A & e f^\top \\ g h^\top & B \\ h^\top & f^\top \\ 0 & f^\top \\ h^\top & 0 \end{pmatrix}$$
--   of the relaxation of (1) together with the rows of $\alpha+\beta$, $\alpha$ and $\beta$ is totally unimodular.
--
--   **Claim.** There is one deterministic, strongly polynomial program which, on input $\mathrm{enc}(F) \mathbin{+\!\!+} \ell \mathbin{+\!\!+} u$ (for a valid $F$, bounds $\ell, u$ with the guarantee of Lemma 16, and $N$ TU), outputs $\ell' \mathbin{+\!\!+} u'$ with one of two properties:
--   1. $\Pi_{\text{narrowed}} = \emptyset$, the hexagon of $\ell', u'$ is empty, and $u'_i - \ell'_i \le m - |R|$; or
--   2. $\ell'_i$ and $u'_i$ are the attained minimum and maximum of $c_i$ over $\Pi_{\text{narrowed}}$, where $c_0 = \alpha+\beta$, $c_1 = \alpha$ and $c_2 = \beta$.
--
--   **Role.** With $N$ TU, each extreme is an LP over $\{N x \le b'\}$ whose objective is a row of $\pm N$. This is the format of the mission's `RowSolver` specification, which has already been reduced to `BoundedValueSpec`. Emptiness needs a feasibility test in addition. The pure-matrix half is `CongruencyTU.lemma_54_system_tu`.
-- source:
--   Nägele, Santiago, Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, arXiv:2109.03148v3, Lemma 54 (p.37, PDF p.38) with the setup (21) on pp.36-37, form (1) and Definition 12 (3-sums, p.8).

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_e0.hex_fe.Def_CongruencyTU_Sums
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern

open Matrix

namespace CongruencyTU

theorem lemma_54_extremes_of_tu :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ (F : Form1) (ℓ u : Fin 3 → ℤ),
      F.Valid → F.Lemma16Bounds ℓ u →
      (Matrix.fromRows (sum3 F.A F.e F.f F.g F.h F.B)
        (Matrix.of fun (i : Fin 3) (j : Fin F.nA ⊕ Fin F.nB) =>
          Sum.elim (fun a => if i = 1 then 0 else F.h a) (fun b => if i = 2 then 0 else F.f b) j)
        ).IsTotallyUnimodular →
      DetRunOK P (F.enc ++ encVec ℓ ++ encVec u) p q ∧
      ∃ ℓ' u' : Fin 3 → ℤ, detOut P (F.enc ++ encVec ℓ ++ encVec u) p = encVec ℓ' ++ encVec u' ∧
        ((F.narrowed ℓ u = ∅ ∧ hexagon ℓ' u' = ∅ ∧ ∀ i, u' i - ℓ' i ≤ (F.m : ℤ) - F.R.card) ∨
          ∀ i : Fin 3,
            (∀ z ∈ F.narrowed ℓ u, ℓ' i ≤ ![z.1 + z.2, z.1, z.2] i ∧ ![z.1 + z.2, z.1, z.2] i ≤ u' i) ∧
            (∃ z ∈ F.narrowed ℓ u, ![z.1 + z.2, z.1, z.2] i = ℓ' i) ∧
            (∃ z ∈ F.narrowed ℓ u, ![z.1 + z.2, z.1, z.2] i = u' i)) := by sorry

end CongruencyTU
