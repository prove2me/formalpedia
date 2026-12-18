-- Prove2me | Theorems.hex_6f.hex_5b.Thm_ExplicitSuperadd_corollary_1
-- name    : ExplicitSuperadd.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:10.129252+00:00
-- url     : https://prove2.me/theorems/6f5ba561-4ce2-51ff-889b-1d9917c45a19
-- title:
--   Corollary 1 (Tensor-coordinate estimate): $H_{\min}(\Phi\otimes\overline\Phi)\le rH(\rho_{M,\gamma,\varepsilon})$ for $U_I=T_{i_1}\otimes\cdots\otimes T_{i_r}$
-- statement:
--   Suppose $n=d^r$ and $k=M^r$, where $d,M\ge2$ and $r\ge1$. Let $T_1,\dots,T_M\in M_d$ be unitary and assume
--
--   $$U_I=T_{i_1}\otimes\cdots\otimes T_{i_r},\qquad I=(i_1,\dots,i_r)\in\{1,\dots,M\}^r.\qquad(44)$$
--
--   Let $H\ge0$ and $\Phi=\Phi^{(k)}_{n,H}$. Under (30) ($F\ge0$, $0<\gamma<1$, $\varepsilon>0$, $H^2=\gamma(I_n+F)^{-1}$, $\operatorname{Tr}F/n\le\varepsilon$), with $s=\gamma^2/(1+\varepsilon)^2$,
--
--   $$H_{\min}(\Phi\otimes\overline\Phi)\le H\big((\Phi\otimes\overline\Phi)(\omega_n)\big)\le rH(\rho_{M,\gamma,\varepsilon}).\qquad(45)$$
--
--   Differences from the source:
--   - encoding: I ∈ {1, …, M}^r, T_1, …, T_M; ℂ^n = (ℂ^d)^{⊗r}, ℂ^k = (ℂ^M)^{⊗r} → I : Fin r → Fin M (labels 0, …, M−1); input indexed by Fin r → Fin d, output by Fin r → Fin M; reason: relabelling only; n = d^r and k = M^r are the cardinalities of these index types
--   - encoding: standing assumption 0 ≤ H ≤ I_n → H ≥ 0 only; reason: H ≤ I_n follows from H² = γ(I_n + F)^{-1} with F ≥ 0, 0 < γ < 1 (trap 36: no redundant hypothesis)
--   - encoding: Tr F → Re Tr F; reason: F ≥ 0, so Tr F is real
--   - encoding: H(ρ_{k,γ,ε}) for a density matrix with eigenvalues (31) → −∑ λ log λ over the list (31) (entRho); reason: the entropy depends only on the spectrum
--   - encoding: Hmin(Φ) = min_{ρ ∈ S_n} H(Φ(ρ)) → sInf of the output entropies over density matrices; reason: the set is nonempty and bounded below by 0 and the minimum is attained, so inf = min
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplemental Material, Corollary 1, p. 4 (PDF 9)

import Definitions.hex_92.hex_07.Def_WolfAreaLaw_entropy
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_de.hex_96.Def_ExplicitSuperadd_TwoCopy
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix
open scoped ComplexOrder

/-- Corollary 1 (Tensor-coordinate estimate), arXiv:2609.26743v2, Supplement p. 4 (PDF 9).
Let `n = d^r` and `k = M^r` with `d, M ≥ 2`, `r ≥ 1`; let `T_1, …, T_M ∈ M_d` be unitary and
`U_I = T_{i_1} ⊗ ⋯ ⊗ T_{i_r}`, `I = (i_1, …, i_r)` (44). Let `H ≥ 0` and `Φ = Φ^{(k)}_{n,H}`. Under (30)
(`F ≥ 0`, `0 < γ < 1`, `ε > 0`, `H² = γ(I_n + F)^{-1}`, `Tr F/n ≤ ε`),
`Hmin(Φ ⊗ Φ̄) ≤ H((Φ ⊗ Φ̄)(ω_n)) ≤ r H(ρ_{M,γ,ε})` (45). -/
theorem corollary_1 (d M r : ℕ) (hd : 2 ≤ d) (hM : 2 ≤ M) (hr : 1 ≤ r)
    (T : Fin M → Matrix (Fin d) (Fin d) ℂ) (hT : ∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (H F : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) (hH0 : H.PosSemidef) (γ ε : ℝ)
    (hF : F.PosSemidef) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) (htr : F.trace.re / (d : ℝ) ^ r ≤ ε) :
    hmin (QFairEx.kronMap (chanPhi (tensorFam T) H) (chanConj (chanPhi (tensorFam T) H))) ≤
        WolfAreaLaw.entropy (QFairEx.kronMap (chanPhi (tensorFam T) H)
          (chanConj (chanPhi (tensorFam T) H)) (SuperaddPerm.maxEnt (Fin r → Fin d))) ∧
      WolfAreaLaw.entropy (QFairEx.kronMap (chanPhi (tensorFam T) H)
          (chanConj (chanPhi (tensorFam T) H)) (SuperaddPerm.maxEnt (Fin r → Fin d))) ≤
        (r : ℝ) * entRho M (sPar γ ε) := by sorry

end ExplicitSuperadd
