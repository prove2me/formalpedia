-- Prove2me | Theorems.hex_bc.hex_ab.Thm_PDPCPolar_eq_38_heralded_average
-- name    : PDPCPolar.eq_38_heralded_average
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:46.319966+00:00
-- url     : https://prove2.me/theorems/bcab8dba-281d-5f1c-a828-2c8e7658dc62
-- title:
--   Eq. (38): for heralded mixtures of symmetric $d$-ary PSCs, $P_{\rm err}(W)=\sum_hq_hP_{\rm err}(W_h)$ and $F(W)=\sum_hq_hF(W_h)$
-- statement:
--   Let $W$ be a heralded mixture of symmetric $d$-ary PSCs with uniform input distribution: $W(u)=\sum_hq_hW_h(u)\otimes|h\rangle\langle h|$, where $q$ is a probability vector on a finite herald set and each $W_h:u\mapsto|\psi^h_u\rangle\langle\psi^h_u|$, $\psi^h_u=Z^u\theta_h$ with $\theta_h$ a unit vector, is a symmetric $d$-ary PSC. Then, with every channel taken with the uniform input distribution,
--   $$P_{\rm err}(W)=\sum_hq_hP_{\rm err}(W_h),\qquad F(W)=\sum_hq_hF(W_h).$$
--
--   Differences from the source:
--   - encoding: CQ channel u ↦ ρ_u with input distribution π → its branches π(u) ρ_u (cqBranches); reason: F(W) and P_err(W) of (36)-(37) are functions of the branches (root fidelity is homogeneous); same values
--   - encoding: herald index h → a finite type η; reason: Lean convention; same instances
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Eq. (38) heralded mixtures: P_err and F average over the herald, p. 10

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_dc.hex_19.Def_PDPCPolar_CQ

open Matrix
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Eq. (38), p. 10.
Let `W` be a heralded mixture of symmetric `d`-ary PSCs with uniform input distribution:
`W(u) = ∑_h q_h W_h(u) ⊗ |h⟩⟨h|` with each `W_h : u ↦ |ψ^h_u⟩⟨ψ^h_u|`, `ψ^h_u = Z^u θ_h`, a
symmetric `d`-ary PSC (`θ_h` unit vectors, `q` a probability vector on the finite herald set).
Then `P_err(W) = ∑_h q_h P_err(W_h)` and `F(W) = ∑_h q_h F(W_h)` (every `W_h` with uniform input). -/
theorem eq_38_heralded_average (d : ℕ) [Fact d.Prime] {η : Type} [Fintype η] [DecidableEq η]
    (q : η → ℝ) (hq : IsProbVec q) (θ : η → ZMod d → ℂ) (hθ : ∀ h, IsUnitVec (θ h)) :
    perr (cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ)) =
        ∑ h, q h * perr (cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h))) ∧
      pairFid (cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ)) =
        ∑ h, q h * pairFid (cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h))) := by sorry

end PDPCPolar
