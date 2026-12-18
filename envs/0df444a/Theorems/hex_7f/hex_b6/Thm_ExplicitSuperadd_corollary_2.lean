-- Prove2me | Theorems.hex_7f.hex_b6.Thm_ExplicitSuperadd_corollary_2
-- name    : ExplicitSuperadd.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:10.366182+00:00
-- url     : https://prove2.me/theorems/7fb6035d-8da7-5f42-9bf8-cecd3bb4faf4
-- title:
--   Corollary 2 (Unbounded additivity violation): $2H_{\min}(\Phi)-H_{\min}(\Phi\otimes\overline\Phi)\ge r[D_M(s)-2\log(1+9/M)]-4\log c$, unbounded as $r\to\infty$
-- statement:
--   Fix $M\ge2$, $0<\gamma<1$, $\varepsilon>0$, $c\ge1$, and put $s=\gamma^2/(1+\varepsilon)^2$, $D_M(s)=2\log M-H(\rho_{M,\gamma,\varepsilon})$. Under the conditions of Corollary 1 ($d\ge2$, $r\ge1$, unitaries $T_1,\dots,T_M\in M_d$, $U_I=T_{i_1}\otimes\cdots\otimes T_{i_r}$, $H\ge0$, $F\ge0$ with (30)), assume (26) holds with $C=c\sqrt{(M+9)^r-M^r}$, i.e. $\|HA(W)H\|\le c\sqrt{(M+9)^r-M^r}\,\gamma\|W\|_2$ for every zero-diagonal Hermitian $W\in M_k$. Then
--
--   $$2H_{\min}(\Phi)-H_{\min}(\Phi\otimes\overline\Phi)\ge r\Big[D_M(s)-2\log\Big(1+\frac9M\Big)\Big]-4\log c.\qquad(47)$$
--
--   Thus a family satisfying these assumptions with fixed $M,\gamma,\varepsilon,c$ has unbounded violations as $r\to\infty$ whenever $D_M(s)>2\log(1+9/M)$: for every $B$ there is $R$ such that every such channel with $r\ge R$ has $2H_{\min}(\Phi)-H_{\min}(\Phi\otimes\overline\Phi)>B$.
--
--   Differences from the source:
--   - encoding: I ∈ {1, …, M}^r, T_1, …, T_M; ℂ^n = (ℂ^d)^{⊗r} → I : Fin r → Fin M; input indexed by Fin r → Fin d; reason: relabelling only
--   - encoding: standing assumption 0 ≤ H ≤ I_n → H ≥ 0 only; reason: H ≤ I_n follows from H² = γ(I_n + F)^{-1} with F ≥ 0, 0 < γ < 1 (trap 36: no redundant hypothesis)
--   - encoding: Tr F → Re Tr F; reason: F ≥ 0, so Tr F is real
--   - encoding: Hmin(Φ) = min_{ρ ∈ S_n} H(Φ(ρ)) → sInf of the output entropies over density matrices; reason: the set is nonempty and bounded below by 0 and the minimum is attained, so inf = min
--   - reading: "a family satisfying these assumptions with fixed M, γ, ε, c has unbounded violations as r → ∞ whenever D_M(s) > 2 log(1 + 9/M)" → ∀ B, ∃ R, every (d, T, H, F) at any r ≥ R satisfying the assumptions has 2Hmin(Φ) − Hmin(Φ ⊗ Φ̄) > B; reason: "unbounded as r → ∞" for every such family, uniformly in the family, which is what (47) gives
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplemental Material, Corollary 2, p. 5 (PDF 10)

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

/-- Corollary 2 (Unbounded additivity violation), arXiv:2609.26743v2, Supplement p. 5 (PDF 10).
Fix `M ≥ 2`, `0 < γ < 1`, `ε > 0`, `c ≥ 1`, `s = γ²/(1+ε)²`, `D_M(s) = 2 log M − H(ρ_{M,γ,ε})`.
(1) For every `d ≥ 2`, `r ≥ 1`, unitaries `T_1, …, T_M ∈ M_d`, `U_I = T_{i_1} ⊗ ⋯ ⊗ T_{i_r}`, and
`H ≥ 0`, `F ≥ 0` with (30), if (26) holds with `C = c √((M+9)^r − M^r)`, then
`2 Hmin(Φ) − Hmin(Φ ⊗ Φ̄) ≥ r [D_M(s) − 2 log(1 + 9/M)] − 4 log c` (47).
(2) Hence, if `D_M(s) > 2 log(1 + 9/M)`, the violation is unbounded as `r → ∞`: for every `B` there
is `R` such that every such channel with `r ≥ R` has `2 Hmin(Φ) − Hmin(Φ ⊗ Φ̄) > B`. -/
theorem corollary_2 (M : ℕ) (hM : 2 ≤ M) (γ ε c : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε : 0 < ε) (hc : 1 ≤ c) :
    (∀ (d r : ℕ), 2 ≤ d → 1 ≤ r →
      ∀ (T : Fin M → Matrix (Fin d) (Fin d) ℂ), (∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ) →
      ∀ (H F : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ), H.PosSemidef → F.PosSemidef →
        H * H = (γ : ℂ) • (1 + F)⁻¹ → F.trace.re / (d : ℝ) ^ r ≤ ε →
        (∀ W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ, IsZeroDiagHerm W →
          SuperaddPerm.opNorm (H * opA (tensorFam T) W * H) ≤
            (c * Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r)) * γ * hsNorm W) →
        (r : ℝ) * (DM M (sPar γ ε) - 2 * Real.log (1 + 9 / (M : ℝ))) - 4 * Real.log c ≤
          2 * hmin (chanPhi (tensorFam T) H) -
            hmin (QFairEx.kronMap (chanPhi (tensorFam T) H) (chanConj (chanPhi (tensorFam T) H)))) ∧
    (2 * Real.log (1 + 9 / (M : ℝ)) < DM M (sPar γ ε) →
      ∀ B : ℝ, ∃ R : ℕ, ∀ (d r : ℕ), R ≤ r → 2 ≤ d → 1 ≤ r →
      ∀ (T : Fin M → Matrix (Fin d) (Fin d) ℂ), (∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ) →
      ∀ (H F : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ), H.PosSemidef → F.PosSemidef →
        H * H = (γ : ℂ) • (1 + F)⁻¹ → F.trace.re / (d : ℝ) ^ r ≤ ε →
        (∀ W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ, IsZeroDiagHerm W →
          SuperaddPerm.opNorm (H * opA (tensorFam T) W * H) ≤
            (c * Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r)) * γ * hsNorm W) →
        B < 2 * hmin (chanPhi (tensorFam T) H) -
            hmin (QFairEx.kronMap (chanPhi (tensorFam T) H) (chanConj (chanPhi (tensorFam T) H)))) := by sorry

end ExplicitSuperadd
