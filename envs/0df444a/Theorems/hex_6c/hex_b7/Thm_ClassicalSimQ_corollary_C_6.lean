-- Prove2me | Theorems.hex_6c.hex_b7.Thm_ClassicalSimQ_corollary_C_6
-- name    : ClassicalSimQ.corollary_C_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:50.050396+00:00
-- url     : https://prove2.me/theorems/6cb77840-9e94-5b76-9730-2fc96eaf817b
-- title:
--   Corollary C.6 — for every $d\ge4$, a binary projective family on $|\Phi_d\rangle$ needs infinite communication
-- statement:
--   For every $d\ge4$ there is a family of binary local projective measurements on $|\Phi_d\rangle$ whose local measurement statistics cannot be simulated with any finite amount of one-way classical communication.
--
--   Stated for the explicit family of the proof: identify $\mathbb C^4$ with the coordinate subspace $\operatorname{span}\{|0\rangle,\dots,|3\rangle\}\subseteq\mathbb C^d$, let $x,y$ range over $\mathbb{CP}^3$, and let
--   $$
--   M^A_x=\{P_{\bar x},\mathbb 1_d-P_{\bar x}\},\qquad M^B_y=\{P_y,\mathbb 1_d-P_y\},
--   $$
--   with the projectors acting on that subspace. Then $p_Q(0,0\mid x,y)=\tfrac1d|\langle x|y\rangle|^2$, and no finite message dimension $d_C$ admits an exact family simulation (jointly measurable responses indexed by $x,y$, as in Theorem C.5).
--
--   Differences from the source:
--   - generalization: there exists a family of binary local projective measurements → the explicit family of Eq. (256) on the coordinate copy of $\mathbb C^4$ in $\mathbb C^d$ (the source's proof); reason: an explicit witness implies the existential statement
--   - reading: the local statistics of the family admit no exact simulation → no family simulation indexed by rays, jointly measurable; reason: as in Theorem C.5: any Definition A.3 simulation restricted to the family gives one
--   - encoding: $|\Phi_d\rangle=d^{-1/2}\sum_j|j\rangle\otimes|j\rangle$ acting on $\mathbb C^d\otimes\mathbb C^d$ → its projector `ObliviousRSP.maxEnt (Fin d)` on `Fin d × Fin d`, Kronecker ordering; reason: the density matrix $|\Phi_d\rangle\langle\Phi_d|$ in the product basis; same object
--   - encoding: shared randomness on an arbitrary probability space $(\Lambda,\Sigma_\Lambda,\mu)$ → $\Lambda$ a type in an arbitrary universe $u$ with a σ-algebra and a probability measure; reason: every probability space has a carrier type; the statement holds in every universe
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Corollary C.6, p. 38, Eqs. (273)-(274)

import Mathlib
import Definitions.hex_52.hex_40.Def_ClassicalSimQ_FamilySim
import Definitions.hex_12.hex_23.Def_ObliviousRSP_maxEnt

namespace ClassicalSimQ

universe u

/-- **Corollary C.6** (higher-dimensional maximally entangled states; de Gois, Santos and Vieira,
arXiv:2609.04182v1, p. 38). For every `d ≥ 4` there is a family of binary local projective
measurements on `|Φ_d⟩` whose local statistics cannot be simulated with any finite amount of
one-way classical communication. Stated for the explicit family of the proof: the family of
Eq. (256) on the coordinate copy `span{|0⟩, …, |3⟩}` of `ℂ⁴` inside `ℂ^d`, complements taken with
respect to `1_d`. -/
theorem corollary_C_6 (d : ℕ) (hd : 4 ≤ d) (dC : ℕ) :
    IsEmpty (FamilyBellSim.{u} d dC (ObliviousRSP.maxEnt (Fin d)) (aliceFam d) (bobFam d)) := by sorry

end ClassicalSimQ
