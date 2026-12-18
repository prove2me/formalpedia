-- Prove2me | Theorems.hex_6d.hex_c1.Thm_ExplicitSuperadd_lemma_4
-- name    : ExplicitSuperadd.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:22.432585+00:00
-- url     : https://prove2.me/theorems/6dc1c6e9-0f8f-5fcb-9cdb-2cb02d94cd0a
-- title:
--   Lemma 4 (Two-copy estimate): $H_{\min}(\Phi\otimes\overline\Phi)\le H((\Phi\otimes\overline\Phi)(\omega_n))\le H(\rho_{k,\gamma,\varepsilon})$
-- statement:
--   Let $n,k\ge2$, let $U_1,\dots,U_k\in M_n$ be unitary, let $H\ge0$, let $\Phi=\Phi^{(k)}_{n,H}$ (Eq. (24)) and let $\overline\Phi(X)=\overline{\Phi(\overline X)}$ be its conjugate channel. Suppose $F\ge0$, $0<\gamma<1$ and $\varepsilon>0$ satisfy
--
--   $$H^2=\gamma(I_n+F)^{-1},\qquad\frac{\operatorname{Tr}F}{n}\le\varepsilon.\qquad(30)$$
--
--   Set $s=\gamma^2/(1+\varepsilon)^2$ and let $\rho_{k,\gamma,\varepsilon}$ be a density matrix with eigenvalues $\frac{1+s(k-1)}{k^2}$, $\frac{1-s}{k^2}$ ($k-1$ times), $\frac1{k^2}$ ($k(k-1)$ times) (31). Then
--
--   $$H_{\min}(\Phi\otimes\overline\Phi)\le H\big((\Phi\otimes\overline\Phi)(\omega_n)\big)\le H(\rho_{k,\gamma,\varepsilon}),\qquad(32)$$
--
--   where $\omega_n$ is the maximally entangled state on $\mathbb C^n\otimes\mathbb C^n$ and $\Phi\otimes\overline\Phi$ acts on entangled inputs.
--
--   Differences from the source:
--   - encoding: M_n, M_k (n × n and k × k complex matrices), U_1, …, U_k → matrices indexed by finite types ι, κ with n = |ι|, k = |κ|; U a family indexed by κ; reason: same objects up to relabelling the bases
--   - encoding: standing assumption 0 ≤ H ≤ I_n → H ≥ 0 only; reason: H ≤ I_n follows from H² = γ(I_n + F)^{-1} with F ≥ 0, 0 < γ < 1 (trap 36: no redundant hypothesis)
--   - encoding: Tr F → Re Tr F; reason: F ≥ 0, so Tr F is real
--   - encoding: H(ρ_{k,γ,ε}) for a density matrix with eigenvalues (31) → −∑ λ log λ over the list (31) (entRho); reason: the entropy depends only on the spectrum
--   - encoding: Hmin(Φ) = min_{ρ ∈ S_n} H(Φ(ρ)) → sInf of the output entropies over density matrices; reason: the set is nonempty and bounded below by 0 and the minimum is attained, so inf = min
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplemental Material, Lemma 4, p. 2 (PDF 7)

import Definitions.hex_92.hex_07.Def_WolfAreaLaw_entropy
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_de.hex_96.Def_ExplicitSuperadd_TwoCopy

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix
open scoped ComplexOrder

/-- Lemma 4 (Two-copy estimate), arXiv:2609.26743v2, Supplement p. 2 (PDF 7).
Let `n, k ≥ 2`, `U_1, …, U_k ∈ M_n` unitary, `H ≥ 0`, `Φ = Φ^{(k)}_{n,H}` (24) and `Φ̄` its entrywise
conjugate channel. Suppose `F ≥ 0`, `0 < γ < 1` and `ε > 0` satisfy `H² = γ(I_n + F)^{-1}` and
`Tr F / n ≤ ε` (30). Set `s = γ²/(1+ε)²` and let `ρ_{k,γ,ε}` have the eigenvalues (31). Then
`Hmin(Φ ⊗ Φ̄) ≤ H((Φ ⊗ Φ̄)(ω_n)) ≤ H(ρ_{k,γ,ε})` (32), `ω_n` the maximally entangled state. -/
theorem lemma_4 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hn : 2 ≤ Fintype.card ι) (hk : 2 ≤ Fintype.card κ)
    (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H F : Matrix ι ι ℂ) (hH0 : H.PosSemidef) (γ ε : ℝ)
    (hF : F.PosSemidef) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) (htr : F.trace.re / (Fintype.card ι : ℝ) ≤ ε) :
    hmin (QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H))) ≤
        WolfAreaLaw.entropy
          (QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι)) ∧
      WolfAreaLaw.entropy
          (QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι)) ≤
        entRho (Fintype.card κ) (sPar γ ε) := by sorry

end ExplicitSuperadd
