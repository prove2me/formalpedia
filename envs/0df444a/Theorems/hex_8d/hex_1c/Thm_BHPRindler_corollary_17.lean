-- Prove2me | Theorems.hex_8d.hex_1c.Thm_BHPRindler_corollary_17
-- name    : BHPRindler.corollary_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:19.428429+00:00
-- url     : https://prove2.me/theorems/8d1c1ad2-c8f7-5495-986d-3b2e391c393c
-- title:
--   Corollary 17 — the qudit Unruh channel is covariant for $U$ on the input and $\bigoplus_k\mathrm{Sym}^k(U)$ on the output
-- statement:
--   Let $d\ge2$ and $0\le z<1$. For every unitary $U\in U(d)$ (in particular every $U\in SU(d)$), every density matrix $\rho$ on the $d$-rail input $\mathbb C^d$ and every $k\ge1$, the $k$-photon block of the output satisfies
--   $$\mathcal E(U\rho U^\dagger)^{(k)}=\mathrm{Sym}^k(U)\,\mathcal E(\rho)^{(k)}\,\mathrm{Sym}^k(U)^\dagger,$$
--   and the channel is covariant (Definition 16) for the defining representation on the input and $R(U)=\bigoplus_{k\ge1}\mathrm{Sym}^k(U)$ on the output: $\mathcal E(U\rho U^\dagger)=R(U)\mathcal E(\rho)R(U)^\dagger$.
--
--   Differences from the source:
--   - generalization: U ∈ SU(d) → U ∈ U(d) (Matrix.unitaryGroup); reason: specializes to SU(d); the extra phase cancels in UρU†
--   - encoding: covariance of the normalized blocks E_k = (k-th block)/s_k → covariance of the unnormalized k-photon blocks of E(ρ); reason: s_k = (1−z)^{d+1}z^{k−1}C(d+k−1,d) does not depend on ρ; equivalent
--   - encoding: k ≥ 1 → Lean index k′ = k − 1 ∈ ℕ (blockA X k′ is the (k′+1)-photon block, Sym^{k′+1}(U)); reason: avoids k − 1
--   - encoding: Definition 11: E(ψ) = Tr_C U ψ U† with U = ⊗ᵢ U_{AᵢCᵢ}(r) on the full Fock space → E(ρ) = Tr_C(VρV†) with V the isometry (50)/(74) from the d-rail input ℂ^d into ℓ²(⊕_{k≥1}Sym^k ⊗ ⊕_{k≥0}Sym^k), extended linearly to mixed inputs; reason: the channel is only applied to the d-rail input (44), where (47)–(50) give exactly this action; z = tanh² r, (1−z)^{(d+1)/2} = 1/cosh^{d+1} r
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Corollary 17, p. 27

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Corollary 17** (arXiv:1007.0997v3, p. 27). The qudit Unruh channel is covariant for the
defining representation `U` on the `d`-rail input and the completely symmetric representations on
the output: for every `U ∈ U(d)` (in particular `U ∈ SU(d)`), density matrix `ρ` and `k ≥ 1`, the
`k`-photon block satisfies `E(UρU†)^{(k)} = Sym^k(U) E(ρ)^{(k)} Sym^k(U)†` (Lean index `k = k'+1`),
and `E(UρU†) = R(U) E(ρ) R(U)†` with `R(U) = ⊕_{k≥1} Sym^k(U)` (Definition 16). -/
theorem corollary_17 (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∀ U ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ ρ : Matrix (Fin d) (Fin d) ℂ,
      DepolGaussian.IsDensity ρ → ∀ k : ℕ,
        blockA (unruh d z (U * ρ * Uᴴ)) k =
          symPow d (k + 1) U * blockA (unruh d z ρ) k * (symPow d (k + 1) U)ᴴ) ∧
    IsCovariant (fun U : Matrix.unitaryGroup (Fin d) ℂ => (U : Matrix (Fin d) (Fin d) ℂ))
      (fun U => symRep d (U : Matrix (Fin d) (Fin d) ℂ)) (unruh d z) := by sorry

end BHPRindler
