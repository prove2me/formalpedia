-- Prove2me | Theorems.hex_49.hex_02.Thm_ChoiAlmostIID_example_a
-- name    : ChoiAlmostIID.example_a
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:30.632995+00:00
-- url     : https://prove2.me/theorems/4902b622-d875-5614-afaa-235cd3f330bf
-- title:
--   Example (a) (Section 3.2) — $\Phi^{\otimes n}$ is $(n\ 0)$-Choi-almost-iid along $\Phi$
-- statement:
--   For every $\Phi\in\mathrm{CPTP}(A,B)$ and every $n\ge1$, the tensor-power channel $\mathcal N_{A^n\to B^n}=\Phi^{\otimes n}$ is $(n\ 0)$-Choi-almost-iid along $\Phi$.
--
--   Differences from the source:
--   - encoding: finite-dimensional (nonzero) Hilbert spaces A, B, E and their n-fold tensor products → C^a for a finite nonempty index type a; A^n indexed by Fin n -> a; composite sites (BE)^n by Fin n -> b x e; reason: Lean convention; nonzero dimension is presupposed by |Omega>, J(.) and <.,.>_nHS (Section 2), so only undefined cases are excluded
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
--   - encoding: Phi^(tensor n) → the linear map on Fin n -> a defined on matrix units, X |-> sum_{x,x prime} X_{x x prime} (tensor_i Phi(|x_i><x prime_i|)); reason: the linear extension of the site-wise action; same map
-- source:
--   arXiv:2610.00442v1, Example (a) (Section 3.2), p. 13

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Example (a) (Section 3.2), p. 13 (tensor-power channels): `Φ^{⊗n}` is `(n 0)`-Choi-almost-iid
along `Φ`, for every `n ≥ 1`. -/
theorem example_a {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    (n : ℕ) (hn : 1 ≤ n) :
    IsChoiAlmostIID n 0 Φ (tensorPowMap Φ n) := by sorry

end ChoiAlmostIID
