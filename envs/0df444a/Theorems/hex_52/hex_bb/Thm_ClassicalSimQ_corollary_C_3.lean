-- Prove2me | Theorems.hex_52.hex_bb.Thm_ClassicalSimQ_corollary_C_3
-- name    : ClassicalSimQ.corollary_C_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:08.11653+00:00
-- url     : https://prove2.me/theorems/52bb575b-8544-543b-bf67-9f14b8e37748
-- title:
--   Corollary C.3 — local statistics of $|\Phi_4\rangle$ need infinite classical communication
-- statement:
--   The local measurement statistics of the maximally entangled ququart state $|\Phi_4\rangle$, under all finite-outcome local POVMs, do not admit a classical simulation (Definition A.3) with any finite message dimension $d_C$.
--
--   So entanglement of the smallest dimension covered by Theorem B.1 already cannot be simulated with a finite one-way message, whatever the shared randomness.
--
--   Differences from the source:
--   - encoding: $|\Phi_d\rangle=d^{-1/2}\sum_j|j\rangle\otimes|j\rangle$ acting on $\mathbb C^d\otimes\mathbb C^d$ → its projector `ObliviousRSP.maxEnt (Fin d)` on `Fin d × Fin d`, Kronecker ordering; reason: the density matrix $|\Phi_d\rangle\langle\Phi_d|$ in the product basis; same object
--   - encoding: shared randomness on an arbitrary probability space $(\Lambda,\Sigma_\Lambda,\mu)$ → $\Lambda$ a type in an arbitrary universe $u$ with a σ-algebra and a probability measure; reason: every probability space has a carrier type; the statement holds in every universe
--   - encoding: outcome and message sets $[n]=\{1,\dots,n\}$, $[d_C]$ → `Fin n`, `Fin dC` (0-based); reason: relabelling; same instances
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Corollary C.3, p. 35

import Mathlib
import Definitions.hex_11.hex_b7.Def_ClassicalSimQ_BellSim
import Definitions.hex_12.hex_23.Def_ObliviousRSP_maxEnt

namespace ClassicalSimQ

universe u

/-- **Corollary C.3** (infinite cost for maximally entangled ququarts; de Gois, Santos and Vieira,
arXiv:2609.04182v1, p. 35). The local measurement statistics of the maximally entangled ququart
state `|Φ₄⟩` (all finite-outcome local POVMs, Definition A.3) do not admit a classical simulation
with any finite message dimension. -/
theorem corollary_C_3 (dC : ℕ) : ¬ SimBell.{u} 4 4 dC (ObliviousRSP.maxEnt (Fin 4)) := by sorry

end ClassicalSimQ
