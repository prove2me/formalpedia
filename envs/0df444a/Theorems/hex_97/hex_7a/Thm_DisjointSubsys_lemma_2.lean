-- Prove2me | Theorems.hex_97.hex_7a.Thm_DisjointSubsys_lemma_2
-- name    : DisjointSubsys.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:47.332379+00:00
-- url     : https://prove2.me/theorems/977a9ecf-01fe-53e4-9a36-e36ffb778b0e
-- title:
--   Lemma 2 — diagrammatic upper bound $\mathbb E\operatorname{tr}\rho_A(U_t)^2\le\sum_{i\text{ even}}\vartheta_i\alpha(t)^i$
-- statement:
--   **Lemma 2** (Diagrammatic upper bound). Consider an $n$-qudit brickwork random quantum circuit with periodic boundary conditions ($n$ even, $q\ge2$) containing a subsystem $A$ with $m\ge1$ disjoint subintervals, alternating with the $m$ intervals of its complement, of arbitrary lengths $\ell_k\ge1$ ($\sum_k\ell_k=n$) and at an arbitrary position on the ring. Then for every depth $t\ge1$ and every unit initial vector $|\varphi\rangle$,
--   $$\mathbb E_{U_t\sim\nu_t}\big[\operatorname{tr}(\rho_A(U_t)^2)\big]\le\sum_{i=0,\ i\text{ even}}^{2m}\vartheta_i\,\alpha(t)^i,\qquad\alpha(t)=\Big(\frac{2q}{q^2+1}\Big)^{t-1},$$
--   where $\vartheta_i$ is the sum of the weights of the annulus diagrams with $i$ cuts, computed from the actual interval lengths.
--
--   Differences from the source:
--   - reading: ϑ_i 'weights, given by products of Hilbert space dimensions of intervals, that are determined from homology constraints on the non-intersecting chords of an annulus' → ϑ_i = Σ over (non-crossing partial matching with m − i/2 chords, puncture face containing every unmatched endpoint) of ∏_chords q^{−|arc away from the puncture face|}; reason: this is the construction described on pp. 24-25 (cuts cannot cross chords; a chord corresponds to its homologous boundary interval); it reproduces every term of Eqs. (3.7) and (3.8)
--   - encoding: A a subsystem with m disjoint subintervals → A = altSubsystem ℓ r: 2m alternating intervals of lengths ℓ k ≥ 1 (Σ ℓ k = n) from base site r; reason: every A of m disjoint intervals whose complement has m intervals is of this form
--   - encoding: Σ_{i=0, i even}^{2m} → Σ over k = 0, …, m of the term with i = 2k; reason: same index set
--   - encoding: probabilities and expectations over U_t ∼ ν_t, ν_t the law of the depth-t brickwork circuit → the gate law gateLaw q n t (independent Haar gates on U(q²), product measure) and the circuit brickwork g; reason: ν_t is by Definition 1 the pushforward of this product measure under g ↦ brickwork g; Pr/E over U_t ∼ ν_t equal Pr/E over g of the same event/integrand composed with brickwork
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, Lemma 2, p. 25

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
import Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork
import Definitions.hex_c9.hex_ff.Def_DisjointSubsys_Subsystem
import Definitions.hex_d1.hex_c7.Def_DisjointSubsys_Diagrams

noncomputable section

namespace DisjointSubsys

open MeasureTheory

/-- **Lemma 2** (Diagrammatic upper bound; arXiv:2609.00126v1, p. 25, Eq. (3.11)). On a ring of
`n` (even) qudits of local dimension `q ≥ 2`, let `A` consist of `m ≥ 1` disjoint intervals
alternating with the `m` intervals of its complement, with arbitrary lengths `ℓ k ≥ 1`
(`Σ ℓ k = n`) and arbitrary position `r` on the ring. For every depth `t ≥ 1` and every unit
initial vector `φ`,
`E_{U_t∼ν_t} tr(ρ_A(U_t)²) ≤ Σ_{i = 0, i even}^{2m} ϑ_i α(t)^i`
(the sum over even `i = 2k`, `k = 0, …, m`). -/
theorem lemma_2 (q n m t : ℕ) (hq : 2 ≤ q) (hn : Even n) (hm : 1 ≤ m)
    (ℓ : Fin (2 * m) → ℕ) (hℓ : ∀ k, 1 ≤ ℓ k) (hsum : ∑ k, ℓ k = n) (r : Fin n)
    (ht : 1 ≤ t) (φ : Config q n → ℂ) (hφ : IsUnitVec φ) :
    ∫ g, purity (rhoA (altSubsystem ℓ r) (brickwork g) φ) ∂gateLaw q n t ≤
      ∑ k ∈ Finset.range (m + 1), vartheta q m ℓ (2 * k) * alpha q t ^ (2 * k) := by sorry

end DisjointSubsys
