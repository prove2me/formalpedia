-- Prove2me | Theorems.hex_6f.hex_99.Thm_PhotonicLXEB_lemma_3
-- name    : PhotonicLXEB.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:05.61148+00:00
-- url     : https://prove2.me/theorems/6f9915b6-2d4e-54ac-86d6-21f4a9af1256
-- title:
--   Lemma 3: average-case anticoncentration from the average AC score (Paley–Zygmund)
-- statement:
--   Let $\rho\in D(\mathrm{Sym}^n(\mathbb C^m))$, $n\ge1$, $\tau\in[0,1]$. Then
--   $$\Pr_{U\sim\mathrm{Haar}(m),\ \mathbf n\sim\mathcal U_{m,n}}\Big[p_{\rho,U}(\mathbf n)\ge\frac\tau{|\mathcal S_{m,n}|}\Big]\ge\frac{(1-\tau)^2}{\mathrm{AC}^{(n)}_\rho},$$
--   the probability being joint over independent $U$ and uniform $\mathbf n$, i.e. $|\mathcal S_{m,n}|^{-1}\sum_{\mathbf n}\mathrm{Haar}\{U:p_{\rho,U}(\mathbf n)\ge\tau/|\mathcal S_{m,n}|\}$ (Eq. (70)).
--
--   Differences from the source:
--   - encoding: Pr over independent U ∼ Haar(m), n ∼ U_{m,n} → |S_{m,n}|⁻¹ Σ_n Haar{U : …} (prJoint); reason: Eq. (70): the joint law of independent U and uniform n
-- source:
--   arXiv:2604.15258v2, Lemma 3, p. 18

import Mathlib
import Definitions.hex_92.hex_ce.Def_PhotonicLXEB_AC

namespace PhotonicLXEB

/-- **Lemma 3** (Bounds for anticoncentration from average AC score), Kolarovszki, Kaposi,
Zimborás, Oszmaniec, arXiv:2604.15258v2, Lemma 3, Eq. (66), p. 18. For every state
`ρ ∈ D(Sym^n(ℂ^m))`, every `τ ∈ [0, 1]` and every `n ≥ 1`,
`Pr_{U∼Haar(m), n∼U_{m,n}}[p_{ρ,U}(n) ≥ τ/|S_{m,n}|] ≥ (1 − τ)²/AC^{(n)}_ρ`, the probability being
joint over independent `U ∼ Haar(m)` and uniform `n ∈ S_{m,n}` (Eq. (70)). -/
theorem lemma_3 (m n : ℕ) (hn : 1 ≤ n) (ρ : Op m n) (hρ : IsSymState ρ)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - τ) ^ 2 / acAvg ρ ≤
      prJoint m n
        {p | τ / ((occPatterns m n).card : ℝ) ≤ outProb ρ (p.1 : Matrix (Fin m) (Fin m) ℂ) p.2} := by sorry

end PhotonicLXEB
