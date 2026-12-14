-- Prove2me | Theorems.hex_74.hex_ea.Thm_RenyiGapFreeGirth_remark_4_2
-- name    : RenyiGapFreeGirth.remark_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:39.818975+00:00
-- url     : https://prove2.me/theorems/74ea07d0-8f84-5521-93b9-70c27b9066bc
-- title:
--   Remark 4.2: the first compression bound alone gives the Hilbert–Schmidt and purity bounds and $H_{\min,p}$ for $0<p\le2$
-- statement:
--   In the setting of Proposition 4.1 ($k\ge1,\gamma\ge2,r\ge1$, $\pi:G\to O(n)$ real orthogonal, $F=F^T$, $0\preceq F\preceq I_n$), assume only the first inequality of (54): $\|FT_AF\|\le C\|A\|_{HS}$ for every $A\in\mathcal A_D$, with $C\ge0$. Then every output state $\rho\in\Phi_F(\mathcal D(\mathbb C^n))$ satisfies $\|\rho-I_D/D\|_{HS}\le C/D$ and $\mathrm{Tr}\rho^2\le(1+C^2/D)/D$, hence $H_{\min,p}(\Phi_F)\ge\log D-\log(1+C^2/D)$ for $0<p\le2$. (The remark's second sentence, that the second inequality is needed only for the largest-eigenvalue bound and $p>2$, is commentary and is not formalized.)
--
--   Differences from the source:
--   - encoding: H_min,p(Φ) as a minimum over D(C^n) → infimum (sInf) of the output-entropy set over all states; reason: the set is nonempty and bounded below by 0, so its infimum is the minimum the paper says is attained
--   - encoding: π : G → O(n) with input states in D(C^n) → [Nonempty ι] (n ≥ 1); reason: excludes only n = 0, where D(C^0) is empty and the minimum in H_min,p is undefined
--   - encoding: Tr ρ² and τ_n of complex matrices (real numbers) → real part of the complex trace; reason: the traces are real; the real part is the value
--   - encoding: matrix indices fixed by the lexicographic orders of S, W, legs and vertices → index types Fin r → S and legs → V_ℓ without an order; reason: no conclusion depends on the order of an orthonormal basis
--   - reading: second sentence of the remark: "The second inequality is needed only for the largest-eigenvalue bound and the estimates at p > 2" → not formalized; reason: it describes which hypothesis the proof of Proposition 4.1 uses, not a property of Φ_F; the remark's mathematical content is the first sentence
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Remark 4.2, p. 14

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Remark 4.2**, arXiv:2610.06533v1, p. 14.
In the setting of Proposition 4.1, the first inequality of (54) alone,
`‖F T_A F‖ ≤ C ‖A‖_HS` for every `A ∈ A_D`, yields the Hilbert–Schmidt and purity bounds of (56)
and hence `H_min,p(Φ_F) ≥ log D − log(1 + C²/D)` for `0 < p ≤ 2`. -/
theorem remark_4_2 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k γ r : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ) (hr : 1 ≤ r)
    (π : G k γ r →* Matrix.orthogonalGroup ι ℝ)
    (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef)
    (C : ℝ) (hC : 0 ≤ C) (h54T : CompressT (brOf π) F C) :
    let D : ℝ := Fintype.card (Br k γ r)
    let a0 : ℝ := 1 + C ^ 2 / D
    let Φ := chanForm (brOf π) F
    (∀ X : Matrix ι ι ℂ, IsState X →
        hsNorm (Φ X - ((D : ℂ))⁻¹ • (1 : Matrix (Br k γ r) (Br k γ r) ℂ)) ≤ C / D ∧
        ((Φ X * Φ X).trace).re ≤ a0 / D) ∧
    (∀ p : ℝ, 0 < p → p ≤ 2 → Real.log D - Real.log a0 ≤ Hmin Φ (p : WithTop ℝ)) := by sorry

end RenyiGapFreeGirth
