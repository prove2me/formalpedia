-- Prove2me | Theorems.hex_7c.hex_b1.Thm_OpCharQT_lemma_3
-- name    : OpCharQT.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:13.493109+00:00
-- url     : https://prove2.me/theorems/7cb1f24a-70b3-5b4e-9e01-2db89bb8dd4a
-- title:
--   Lemma 3: the maximal CHSH value observed in $T_N$ is $2\sqrt2\cos(\theta-\pi/4)$ (corrected: $N\ge1$)
-- statement:
--   Fix $\theta\in(0,\pi/4]$ and a level $N\ge1$ of the teleportation hierarchy. The correlation matrices observed in $T_N$ are the targets $C=K_{\vartheta(\vec m_1)}C^{(r)}_\mu K_{\vartheta(\vec m_2)}$ for all zero-padded settings $\vec 0_{n_1}\circ r\circ\vec 0_{n_2}$ with $n_1+1+n_2=N$ and all outcomes $\vec m_1\circ\mu\circ\vec m_2$. The maximum, over all these matrices and all Alice settings $s\ne s'$ and Bob settings $t\ne t'$ in $\mathbb Z_3$, of the CHSH value
--   $$\big|C_{st}+C_{st'}+C_{s't}-C_{s't'}\big|$$
--   equals $2\sqrt2\cos(\theta-\pi/4)$.
--
--   Since $2\sqrt2\cos(\theta-\pi/4)\in(2,2\sqrt2]$, every level of the hierarchy violates a CHSH inequality, which the later characterization requires.
--
--   Differences from the source:
--   - correction: "for any N ∈ ℕ", which includes N = 0 → N ≥ 1; reason: T₀ only produces C^(0)_00 = M^(0) = diag(1, −1, 1, 1), whose maximal CHSH value is 2 < 2√2 cos(θ − π/4) for θ ∈ (0, π/4]; T₁ is the group generator experiment (Remark 2); excluded: the level N = 0
--   - reading: "the maximum CHSH value observed in T_N" → maximum over all target matrices of level N and all settings s ≠ s′, t ≠ t′ of |C_st + C_st′ + C_s′t − C_s′t′|; reason: the proof reads "all possible CHSH observables" off the correlation matrices; exchanging s with s′ or t with t′ places the minus sign at each of the four terms, and the absolute value covers the overall sign
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Lemma 3, p. 4

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic

set_option autoImplicit false

namespace OpCharQT

/-- Lemma 3 (arXiv:2610.03694v2, p. 4), corrected to `N ≥ 1`. For `θ ∈ (0, π/4]` and every
`N ≥ 1`, the maximum of the CHSH values `|C_{st} + C_{st'} + C_{s't} − C_{s't'}|` over all target
correlation matrices `C = K_{ϑ(m₁)} C⁽ʳ⁾_μ K_{ϑ(m₂)}` of level `T_N` (zero-padded settings
`0_{n₁} ∘ r ∘ 0_{n₂}`, `n₁ + 1 + n₂ = N`, outcomes `m₁ ∘ μ ∘ m₂`) and all settings `s ≠ s'`,
`t ≠ t'` in `ℤ₃` is `2√2 cos(θ − π/4)`. -/
theorem lemma_3 (θ : ℝ) (hθ : 0 < θ ∧ θ ≤ Real.pi / 4) (N : ℕ) (hN : 1 ≤ N) :
    IsGreatest {x : ℝ | ∃ (m₁ : List Z22) (r : Fin 3) (μ : Z22) (m₂ : List Z22),
        m₁.length + 1 + m₂.length = N ∧ ∃ s s' t t' : Fin 3, s ≠ s' ∧ t ≠ t' ∧
          x = |chshMat (corrTarget θ m₁ r μ m₂) s s' t t'|}
      (2 * Real.sqrt 2 * Real.cos (θ - Real.pi / 4)) := by sorry

end OpCharQT
