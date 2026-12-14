-- Prove2me | Theorems.hex_79.hex_2e.Thm_BeyondKappaQLS_corollary_6
-- name    : BeyondKappaQLS.corollary_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:52.329756+00:00
-- url     : https://prove2.me/theorems/792e1d64-2d74-5ce7-b545-56edd870bc29
-- title:
--   Corollary 6 (the truncated state-preparation oracle $O_{b_{\mathrm{eff}}}$ is $O(\varepsilon\|x\|/\alpha_{\kappa_{\mathrm{eff}}})$-close to $O_b$)
-- statement:
--   Let $A$ be an invertible complex $N\times N$ matrix with $\|A\|\le1$, $|b\rangle$ a unit vector prepared by a unitary $O_b$ ($O_b|0\rangle=|b\rangle$), $x=A^{-1}|b\rangle$, $0<\varepsilon<1$ and $\alpha_{\kappa_{\mathrm{eff}}}\ge\kappa_{\mathrm{eff}}$. Define $|b_{\mathrm{eff}}\rangle=\Pi_{\mathrm{left},[\alpha_{\kappa_{\mathrm{eff}}}^{-1},1]}|b\rangle/\|\Pi_{\mathrm{left},[\alpha_{\kappa_{\mathrm{eff}}}^{-1},1]}|b\rangle\|$ (77). Let $O_{b_{\mathrm{eff}}}=VO_b$, where $V$ is the Palais matrix of $|b\rangle,|b_{\mathrm{eff}}\rangle$, and $O_{b_{\mathrm{eff}}}=O_b$ if $|b_{\mathrm{eff}}\rangle=|b\rangle$. Then:
--   - if $|b_{\mathrm{eff}}\rangle\ne|b\rangle$, $V$ is a unitary of determinant $+1$ with $V|b\rangle=|b_{\mathrm{eff}}\rangle$ that acts trivially on $\mathrm{Span}^\perp(|b\rangle,|b_{\mathrm{eff}}\rangle)$, i.e. the unique such matrix of Lemma 5;
--   - $O_{b_{\mathrm{eff}}}|0\rangle=|b_{\mathrm{eff}}\rangle$;
--   - (78) $\|O_{b_{\mathrm{eff}}}-O_b\|\le\sqrt{2-2\sqrt{1-\varepsilon^2\|x\|^2/\alpha_{\kappa_{\mathrm{eff}}}^2}}$, and explicitly $\|O_{b_{\mathrm{eff}}}-O_b\|\le\sqrt2\,\varepsilon\|x\|/\alpha_{\kappa_{\mathrm{eff}}}$ (the $O(\varepsilon\|x\|/\alpha_{\kappa_{\mathrm{eff}}})$ of (78)).
--
--   Differences from the source:
--   - encoding: an invertible square matrix A, vectors |b⟩, x → A : Matrix (Fin N) (Fin N) ℂ, vectors Fin N → ℂ, every N; reason: the paper's finite-dimensional setting; same objects
--   - encoding: Π_right,S = Σ_{σ_j∈S}|v_j⟩⟨v_j|, Π_left,S = Σ_{σ_j∈S}|u_j⟩⟨u_j| from an SVD → 1_S(√(A†A)), 1_S(√(AA†)) by the Hermitian functional calculus; reason: equal to the paper's sums for every SVD (also with repeated singular values); basis-independent
--   - encoding: √(1 − ε²‖x‖²/α²) in (78) → Real.sqrt, which is 0 when the radicand is negative; reason: the radicand can be negative when ε > 1/√2 (‖x‖ can reach κ_eff/√(1−ε²)); there the bound reads √2, which still holds since ‖O_beff − O_b‖ = √(2 − 2‖Π_left|b⟩‖) ≤ √2; wherever the radicand is ≥ 0 it is the paper's bound
--   - generalization: = O(ε‖x‖/α_κeff) → ≤ √2·ε‖x‖/α_κeff, for every 0 < ε < 1; reason: an explicit constant implies the O(·); √(2 − 2√(1−u²)) ≤ √2·u on [0,1], and √2 ≤ √2·u for u ≥ 1
--   - reading: V = the unique unitary of determinant +1 rotating |b⟩ to |b_eff⟩ and acting trivially on Span⊥ → V = the Palais matrix of |b⟩, |b_eff⟩, with a clause stating these properties when |b_eff⟩ ≠ |b⟩; O_beff = O_b when |b_eff⟩ = |b⟩; reason: Lemma 5 gives existence and uniqueness; the convention for |b_eff⟩ = |b⟩ is the paper's (proof, p. 25)
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Corollary 6, p. 25

import Mathlib
import Definitions.hex_e0.hex_7b.Def_BeyondKappaQLS_Palais
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query

set_option autoImplicit false

open Matrix

namespace BeyondKappaQLS

/-- **Corollary 6** (arXiv:2607.07691v2, p. 25). Under the assumptions of Theorem 1 (`A` invertible
with `‖A‖ ≤ 1`, `|b⟩` a unit vector, `x = A⁻¹|b⟩`, `0 < ε < 1`), let `O_b` be a unitary with
`O_b|0⟩ = |b⟩`, let `α_κeff ≥ κ_eff`, `|b_eff⟩ = Π_left,[α_κeff⁻¹,1]|b⟩ / ‖Π_left,[α_κeff⁻¹,1]|b⟩‖`
(77), and `O_{b_eff} = V O_b` with `V` the Palais matrix rotating `|b⟩` to `|b_eff⟩`
(`O_{b_eff} = O_b` if `|b_eff⟩ = |b⟩`). Then: when `|b_eff⟩ ≠ |b⟩`, `V` is a unitary of
determinant `+1` with `V|b⟩ = |b_eff⟩` acting trivially on `Span⊥(|b⟩, |b_eff⟩)` (so it is the
matrix of Lemma 5); `O_{b_eff}|0⟩ = |b_eff⟩`; and (78)
`‖O_{b_eff} − O_b‖ ≤ √(2 − 2√(1 − ε²‖x‖²/α_κeff²))`, which is `O(ε‖x‖/α_κeff)`, explicitly
`‖O_{b_eff} − O_b‖ ≤ √2 · ε‖x‖/α_κeff`. -/
theorem corollary_6 {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A)
    (hA1 : opNorm A ≤ 1) (b : Fin N → ℂ) (hb : vnorm b = 1) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hOb : IsStatePrep Ob b) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (α : ℝ) (hα : effCond A b ε ≤ α) :
    (bEff A b α ≠ b →
      palais b (bEff A b α) ∈ unitaryGroup (Fin N) ℂ ∧ (palais b (bEff A b α)).det = 1 ∧
      palais b (bEff A b α) *ᵥ b = bEff A b α ∧
      ∀ v : Fin N → ℂ, star b ⬝ᵥ v = 0 → star (bEff A b α) ⬝ᵥ v = 0 →
        palais b (bEff A b α) *ᵥ v = v) ∧
    obEff A b α Ob *ᵥ ket0 = bEff A b α ∧
    opNorm (obEff A b α Ob - Ob) ≤
      Real.sqrt (2 - 2 * Real.sqrt (1 - ε ^ 2 * vnorm (solution A b) ^ 2 / α ^ 2)) ∧
    opNorm (obEff A b α Ob - Ob) ≤ Real.sqrt 2 * ε * vnorm (solution A b) / α := by sorry

end BeyondKappaQLS
