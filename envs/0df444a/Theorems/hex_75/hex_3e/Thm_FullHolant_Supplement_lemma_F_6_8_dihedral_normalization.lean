-- Prove2me | Theorems.hex_75.hex_3e.Thm_FullHolant_Supplement_lemma_F_6_8_dihedral_normalization
-- name    : FullHolant.Supplement.lemma_F_6_8_dihedral_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:21:27.85028+00:00
-- url     : https://prove2.me/theorems/753eb80a-bf4e-58d3-be96-3023fa7992ec
-- title:
--   Theorem F.6.8 (dihedral normalization) — $D = \mathrm{diag}(q,1)$ symmetrizes the rotation and $R(s)R(t) = R(st)$
-- statement:
--   Let $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, $Z = \operatorname{diag}(1,-1)$, $P = \begin{pmatrix}1&1\\1&-1\end{pmatrix}$ and $R(s) = \frac12\begin{pmatrix}1+s&1-s\\1-s&1+s\end{pmatrix}$. Let $R = \begin{pmatrix}\alpha&\beta\\\gamma&\alpha\end{pmatrix}$ with $\beta \ne 0$, choose $q \ne 0$ with $q^2 = \gamma/\beta$, and put $D = \operatorname{diag}(q, 1)$.
--
--   1. $D^{\mathsf T} X D = qX$, so $D \in \mathrm{GO}(X)$.
--   2. $DZ = ZD$, so $DZD^{-1} = Z$.
--   3. With $\delta = q\beta$, one has $DR = \begin{pmatrix}\alpha&\delta\\\delta&\alpha\end{pmatrix} D$, i.e. $DRD^{-1} = \begin{pmatrix}\alpha&\delta\\\delta&\alpha\end{pmatrix}$. Moreover $\delta = q\beta = \gamma/q$.
--   4. In Walsh coordinates, $\begin{pmatrix}\alpha&\delta\\\delta&\alpha\end{pmatrix} P = P \operatorname{diag}(\alpha+\delta, \alpha-\delta)$.
--   5. If $\alpha + \delta \ne 0$, then with $s_0 = (\alpha-\delta)/(\alpha+\delta)$,
--   $$\begin{pmatrix}\alpha&\delta\\\delta&\alpha\end{pmatrix} = (\alpha+\delta)\, R(s_0).$$
--   6. $R(s)\,R(t) = R(st)$ for all $s, t$.
--
--   These are the computations normalizing the odd dihedral case: after the global change of basis $D \in \mathrm{GO}(X)$, which fixes $[Z]$, the rotation classes become exactly $\{[R(s)] : s \in \mu_N\}$, a group by item 6.
--
--   **Formalization Note.** Matrices are explicit $2\times2$ complex matrices. Conjugation identities are stated without inverses, as $DM = M'D$ or $MP = PM'$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.8, odd dihedral case ('Choose q ∈ Q̄× with q² = γ/β, and put D = diag(q,1). Then DᵀXD = qX, so D ∈ GO(X). Moreover DZD⁻¹ = Z. With δ = qβ = q⁻¹γ, DRD⁻¹ = (α δ; δ α). In Walsh coordinates, P⁻¹(DRD⁻¹)P = diag(α+δ, α−δ) ... DRD⁻¹ = (α+δ)R(s0) ... Since R(s)R(t) = R(st)'), pp.F-31–F-32 (PDF pp.49–50).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_8_dihedral_normalization
    (α β γ q : ℂ) (hβ : β ≠ 0) (hq : q ≠ 0) (hq2 : q ^ 2 = γ / β) :
    (!![q, 0; 0, 1]).transpose * !![0, 1; 1, 0] * !![q, 0; 0, 1] = q • !![0, 1; 1, 0] ∧
    !![q, 0; 0, 1] * !![1, 0; 0, -1] = !![1, 0; 0, -1] * !![q, 0; 0, 1] ∧
    !![q, 0; 0, 1] * !![α, β; γ, α] = !![α, q * β; q * β, α] * !![q, 0; 0, 1] ∧
    q * β = γ / q ∧
    (∀ δ : ℂ, !![α, δ; δ, α] * !![1, 1; 1, -1] = !![1, 1; 1, -1] * !![α + δ, 0; 0, α - δ]) ∧
    (∀ δ : ℂ, α + δ ≠ 0 →
      !![α, δ; δ, α] = (α + δ) • ((1 / 2 : ℂ) • !![1 + (α - δ) / (α + δ), 1 - (α - δ) / (α + δ);
        1 - (α - δ) / (α + δ), 1 + (α - δ) / (α + δ)])) ∧
    (∀ s t : ℂ, ((1 / 2 : ℂ) • !![1 + s, 1 - s; 1 - s, 1 + s]) * ((1 / 2 : ℂ) • !![1 + t, 1 - t; 1 - t, 1 + t]) =
      (1 / 2 : ℂ) • !![1 + s * t, 1 - s * t; 1 - s * t, 1 + s * t]) := by sorry

end FullHolant.Supplement
