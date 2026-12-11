-- Prove2me | Theorems.hex_af.hex_d5.Thm_DaviesMFHeis_proposition_2_3
-- name    : DaviesMFHeis.proposition_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:37.225987+00:00
-- url     : https://prove2.me/theorems/afd51e45-d588-50db-9f88-6023532cb371
-- title:
--   Proposition 2.3 — $S^2_{\rm tot}=\sum_s s(s+1)\Pi_s$ and $H=\tfrac38-\tfrac1{2n}\sum_s s(s+1)\Pi_s$, hence $-S^2_{\rm tot}/n=2H-\tfrac34$
-- statement:
--   **Proposition 2.3 (Heisenberg spectrum), in the exact form of its proof (A.16)–(A.17).** Let $n\ge1$, let $\mathcal S=\{n/2-k:k\in\mathbb N,\ 2k\le n\}$ and let $\Pi_s$ be the spectral projection of $S^2_{\rm tot}$ for the eigenvalue $s(s+1)$. Then
--
--   1. $\sum_{s\in\mathcal S}\Pi_s=\mathbb 1$;
--   2. $S^2_{\rm tot}=\sum_{s\in\mathcal S}s(s+1)\,\Pi_s$;
--   3. the Hamiltonian of Eq. (1.1), $H_{(1.1)}=-\frac1n\sum_{i<j}S_i\cdot S_j$, satisfies $$H_{(1.1)}=\tfrac38\,\mathbb 1-\frac1{2n}\sum_{s\in\mathcal S}s(s+1)\,\Pi_s;$$
--   4. consequently $-\frac1n S^2_{\rm tot}=2H_{(1.1)}-\tfrac34\mathbb 1$.
--
--   So, up to the shift and rescaling of item 4, $H=-\frac1n\sum_s s(s+1)\Pi_s$ (Eq. (2.8)), which is the Hamiltonian used by every other item of the mission.
--
--   **Formalization Note** $\Pi_s$ is the projection onto the isotypic component $V_s\boxtimes W_{Q(s)}$ of Theorem 2.2; it is defined here as the eigenprojection of the Casimir $S^2_{\rm tot}$, which is the same operator by (A.12).
--
--   Differences from the source:
--   - generalization: 'up to a shift and rescaling of the spectrum, H = −(1/n) Σ_s s(s+1)Π_s' (Eq. (2.8)) → the exact identities of the proof (A.16)–(A.17), Σ_s Π_s = 1, and the explicit relation −S²_tot/n = 2H − 3/4; reason: the exact form implies the printed qualitative statement and records the shift and scale used by the rest of the paper
--   - encoding: Π_s = projection onto V_s ⊠ W_{Q(s)} (Theorem 2.2) → Π_s = spectral projection of S²_tot for s(s+1); reason: the Casimir acts as s(s+1) exactly on the spin-s component ((A.12), p. 29)
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition 2.3, p. 7

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition 2.3** (p. 7), in the exact form of its proof (A.16)–(A.17), p. 29: the spin
projections resolve the identity, `S²_tot = ∑_s s(s+1) Π_s`, the printed Hamiltonian (1.1) is
`H = (3/8)·1 − (1/(2n)) ∑_s s(s+1) Π_s`, and the Hamiltonian `Hn = −(1/n) S²_tot` used in every other
item is `2H − 3/4`. -/
theorem proposition_2_3 (n : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ spins n, Pi n s = 1 ∧
    S2tot n = ∑ s ∈ spins n, ((s * (s + 1) : ℝ) : ℂ) • Pi n s ∧
    H11 n = (3 / 8 : ℂ) • (1 : Op n) -
      ((2 * (n : ℂ))⁻¹) • ∑ s ∈ spins n, ((s * (s + 1) : ℝ) : ℂ) • Pi n s ∧
    Hn n = (2 : ℂ) • H11 n - (3 / 4 : ℂ) • (1 : Op n) := by sorry

end DaviesMFHeis
