-- Prove2me | Theorems.hex_77.hex_fd.Thm_BHPRindler_eq_86_88
-- name    : BHPRindler.eq_86_88
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:24.455142+00:00
-- url     : https://prove2.me/theorems/77fd7793-6f70-52bb-bbbe-4d78682c545c
-- title:
--   Eqs. (86) and (88) — $\rho_A=\mathcal E(\pi_A)$ and $\rho_C=\mathcal E_c(\pi_A)$ are proportional to the identity on each block
-- statement:
--   Let $d\ge2$, $0\le z<1$ and $T_{d,z}=\frac1d(1-z)^{d+1}$. Then
--   $$\rho_A=\mathcal E(\pi_A)=T_{d,z}\bigoplus_{k\ge1}k\,z^{k-1}I_{\mathrm{Sym}^k},\qquad \rho_C=\mathcal E_c(\pi_A)=T_{d,z}\bigoplus_{k\ge1}(d+k-1)z^{k-1}I_{\mathrm{Sym}^{k-1}},$$
--   i.e. $\rho_A$ is diagonal with entry $T_{d,z}|m|z^{|m|-1}$ at the tuple $m$ ($|m|\ge1$), and $\rho_C$ is diagonal with entry $T_{d,z}(d+|I|)z^{|I|}$ at the tuple $I$ (C-block $k=|I|+1$). Eq. (86) is on p. 30 and Eq. (88) on p. 32.
--
--   Differences from the source:
--   - encoding: Definition 11: E(ψ) = Tr_C U ψ U† with U = ⊗ᵢ U_{AᵢCᵢ}(r) on the full Fock space → E(ρ) = Tr_C(VρV†) with V the isometry (50)/(74) from the d-rail input ℂ^d into ℓ²(⊕_{k≥1}Sym^k ⊗ ⊕_{k≥0}Sym^k), extended linearly to mixed inputs; reason: the channel is only applied to the d-rail input (44), where (47)–(50) give exactly this action; z = tanh² r, (1−z)^{(d+1)/2} = 1/cosh^{d+1} r
--   - encoding: C-block k with basis the (k−1)-photon tuples → entry indexed by the tuple I, with k − 1 = |I|; reason: same matrix
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Eqs. (86) and (88), p. 30

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Eqs. (86) and (88)** (arXiv:1007.0997v3, pp. 30, 32). For `d ≥ 2` and `0 ≤ z < 1`, the Unruh
channel output and the complementary output of the maximally mixed input `π_A` are diagonal:
`ρ_A = E(π_A) = (1/d)(1−z)^{d+1} ⊕_{k≥1} k z^{k−1} I_{Sym^k}` and
`ρ_C = E_c(π_A) = (1/d)(1−z)^{d+1} ⊕_{k≥1} (d+k−1) z^{k−1} I_{Sym^{k−1}}` (C-block `k` holds the
tuples `I` with `|I| = k − 1`, so its entry is `T_{d,z} (d + |I|) z^{|I|}`). -/
theorem eq_86_88 (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    rhoA d z = Matrix.diagonal (fun m : OutA d =>
      ((Tdz d z * (photons m.1 : ℝ) * z ^ (photons m.1 - 1) : ℝ) : ℂ)) ∧
    rhoC d z = Matrix.diagonal (fun I : Occ d =>
      ((Tdz d z * ((d : ℝ) + photons I) * z ^ photons I : ℝ) : ℂ)) := by sorry

end BHPRindler
