-- Prove2me | Theorems.hex_c2.hex_41.Thm_ChoiAlmostIID_example_b
-- name    : ChoiAlmostIID.example_b
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:47.004699+00:00
-- url     : https://prove2.me/theorems/c24159d5-dcfe-58a6-881f-a5e0c7f5cf32
-- title:
--   Example (b) (Section 3.2), Eq. (60) — permutation-averaged $\Phi^{\otimes(n-r)}\otimes\mathcal D^{(r)}$ is $(n\ r)$-Choi-almost-iid
-- statement:
--   Let $\Phi\in\mathrm{CPTP}(A,B)$, $n\ge1$, $0\le r\le n$, and let $\mathcal D^{(r)}\in\mathrm{CPTP}(A^r,B^r)$ be an arbitrary channel. Then
--   $$\mathcal N_{A^n\to B^n}=\frac1{n!}\sum_{\pi\in S_n}\mathcal U^\pi_{B^n}\circ(\Phi^{\otimes(n-r)}\otimes\mathcal D^{(r)})\circ\mathcal U^{\pi,\dagger}_{A^n},\qquad\mathcal U^\pi(\cdot)=U^\pi(\cdot)U^{\pi\dagger},$$
--   is $(n\ r)$-Choi-almost-iid along $\Phi$. $\Phi^{\otimes(n-r)}$ acts on the first $n-r$ sites and $\mathcal D^{(r)}$ on the last $r$.
--
--   Differences from the source:
--   - encoding: finite-dimensional (nonzero) Hilbert spaces A, B, E and their n-fold tensor products → C^a for a finite nonempty index type a; A^n indexed by Fin n -> a; composite sites (BE)^n by Fin n -> b x e; reason: Lean convention; nonzero dimension is presupposed by |Omega>, J(.) and <.,.>_nHS (Section 2), so only undefined cases are excluded
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
--   - encoding: Phi^(n-r) tensor D^(r) (positions not specified) → Phi^(n-r) on the first n - r sites, D^(r) on the last r sites; reason: the average over all of S_n makes the choice immaterial
-- source:
--   arXiv:2610.00442v1, Example (b) (Section 3.2), p. 14

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Example (b) (Section 3.2), Eq. (60), p. 14 (convex mixtures with a fixed number of defects):
for every channel `𝒟^{(r)} ∈ CPTP(A^r, B^r)`,
`𝒩 = (1/n!) Σ_{π ∈ S_n} 𝒰^π_{B^n} ∘ (Φ^{⊗(n−r)} ⊗ 𝒟^{(r)}) ∘ 𝒰^{π,†}_{A^n}` is
`(n r)`-Choi-almost-iid along `Φ` (`Φ^{⊗(n−r)}` on the first `n − r` sites, `𝒟^{(r)}` on the last
`r`). -/
theorem example_b {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) (D : SupOp (Fin r → a) (Fin r → b)) (hD : IsCPTP D) :
    IsChoiAlmostIID n r Φ (defectMixture Φ hr D) := by sorry

end ChoiAlmostIID
