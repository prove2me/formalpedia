-- Prove2me | Theorems.hex_cf.hex_c9.Thm_ClassicalSimQ_proposition_C_2
-- name    : ClassicalSimQ.proposition_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:34.38053+00:00
-- url     : https://prove2.me/theorems/cfc99fe0-632a-5db9-a4d6-67afe62011ed
-- title:
--   Proposition C.2 — a simulation of $|\Phi_d\rangle$ with $d_C$ messages gives quantum-communication simulation with $\le d^2d_C$ messages
-- statement:
--   Let $d\ge2$ and let $|\Phi_d\rangle=d^{-1/2}\sum_{j=0}^{d-1}|j\rangle\otimes|j\rangle$ be the maximally entangled state. If the local measurement statistics of $|\Phi_d\rangle$ (all finite-outcome local POVMs) admit a classical simulation with message dimension $d_C$ (Definition A.3), then arbitrary $d$-dimensional quantum communication admits an exact classical simulation (Definition A.1) with message dimension
--   $$
--   d_C'\le d^2d_C.
--   $$
--
--   Up to the factor $d^2$, simulating $|\Phi_d\rangle$ and simulating $d$-dimensional quantum communication are equivalent at the level of finiteness; with Theorem B.1 this gives Corollaries C.3 and C.4.
--
--   Differences from the source:
--   - encoding: $|\Phi_d\rangle=d^{-1/2}\sum_j|j\rangle\otimes|j\rangle$ acting on $\mathbb C^d\otimes\mathbb C^d$ → its projector `ObliviousRSP.maxEnt (Fin d)` on `Fin d × Fin d`, Kronecker ordering; reason: the density matrix $|\Phi_d\rangle\langle\Phi_d|$ in the product basis; same object
--   - encoding: shared randomness on an arbitrary probability space $(\Lambda,\Sigma_\Lambda,\mu)$ → $\Lambda$ a type in an arbitrary universe $u$ with a σ-algebra and a probability measure; reason: every probability space has a carrier type; the statement holds in every universe
--   - encoding: outcome and message sets $[n]=\{1,\dots,n\}$, $[d_C]$ → `Fin n`, `Fin dC` (0-based); reason: relabelling; same instances
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Proposition C.2, p. 34, Eqs. (238)-(239)

import Mathlib
import Definitions.hex_d8.hex_85.Def_ClassicalSimQ_Sim
import Definitions.hex_11.hex_b7.Def_ClassicalSimQ_BellSim
import Definitions.hex_12.hex_23.Def_ObliviousRSP_maxEnt

namespace ClassicalSimQ

universe u

/-- **Proposition C.2** (from maximally entangled states to quantum communication; de Gois,
Santos and Vieira, arXiv:2609.04182v1, p. 34, Eq. (239)). Let `d ≥ 2` and
`|Φ_d⟩ = d^{-1/2} ∑_j |j⟩ ⊗ |j⟩` (Eq. (238)). If the local measurement statistics of `|Φ_d⟩`
admit a classical simulation (Definition A.3) with message dimension `d_C`, then arbitrary
`d`-dimensional quantum communication (Definition A.1) admits a classical simulation with message
dimension `d_C' ≤ d² d_C`. -/
theorem proposition_C_2 (d : ℕ) (hd : 2 ≤ d) (dC : ℕ)
    (h : SimBell.{u} d d dC (ObliviousRSP.maxEnt (Fin d))) :
    ∃ dC' : ℕ, dC' ≤ d ^ 2 * dC ∧ Sim.{u} d dC' := by sorry

end ClassicalSimQ
