-- Prove2me | Theorems.hex_4d.hex_fa.Thm_RobustTechReg_lemma8_dominance_v2
-- name    : RobustTechReg.lemma8_dominance_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:00:08.1241+00:00
-- url     : https://prove2.me/theorems/4dfa213f-9540-5484-b34f-8bda4c0d63a7
-- title:
--   Lemma 8 — the adaptive sandbox dominates limited, decreasing mechanisms (weak and strict)
-- statement:
--   This is Lemma 8 of the paper (dominance by the adaptive sandbox), with both the weak and the strict part of dominance. It requires a nondegenerate prior and assumes the hard limit explicitly.
--
--   Let $\bar\ell$ be a $\mathcal G$-stopping level and let $\varphi^*=\varphi^*(\bar\ell)$ be the adaptive sandbox: $\varphi^*_s=0$ for $s\le\bar\ell$ and $\varphi^*_s=+\infty$ for $s>\bar\ell$. Assume the prior is nondegenerate, $0<\mu_{0-}=\mathbb P(\theta=1)<1$. Let $\varphi\in\Phi$ be a mechanism such that, almost surely,
--
--   1. $\varphi_l=+\infty$ for every level $l>\bar\ell$ (the hard limit);
--   2. $\varphi_b\le\varphi_a$ whenever $a\le b\le\bar\ell$ (transfers decrease up to the limit);
--   3. $\varphi_{\bar\ell}$ is finite;
--   4. $\varphi$ is not equivalent to $\varphi^*$, i.e. there is no $\mathcal G_0$-measurable $\alpha$ with $\varphi_s=\varphi^*_s+\alpha$ a.s. for every $\mathcal G$-stopping level $s$.
--
--   Then $\varphi^*$ dominates $\varphi$:
--
--   $$
--   \mathbb E\big[V(\mu_{\ell^*(\varphi)},\ell^*(\varphi))\big]\le\mathbb E\big[V(\mu_{\ell^*(\varphi^*)},\ell^*(\varphi^*))\big]\quad\text{for all }(\mathcal F,U)\in\mathbb F\times\mathcal U,
--   $$
--
--   and the inequality is strict for at least one pair $(\mathcal F,U)$. Here $\ell^*(\cdot)=\ell^*(\cdot,\mathcal F,U)$ is the agent's largest optimal stopping level and $\mu_\ell=\mathbb E[\theta\mid\mathcal F_\ell]$ is the agent's belief.
--
--   In the proof of Theorem 2, Step 1 uses this lemma to show that the sandbox improves on every dually-robust mechanism that decreases up to its limit. The source's proof of Lemma 8 (pp. 63–64) shows only the weak inequality. The strict part needs a separate argument: since $\varphi\not\sim\varphi^*$, the event $\{\varphi_{\bar\ell}<\varphi_0\}$ has positive probability, and mutual absolute continuity of the two states puts positive mass on its bad-state part.
--
--   **Formalization Note** The source states Lemma 8 for $\varphi\in\Phi^*$ with $\varphi_{\ell_1}\ge\varphi_{\ell_2}$ for $\mathcal G$-stopping levels $\ell_1\le\ell_2\le\bar\ell$. Here the hard limit (which the paper obtains from Proposition 1 / Corollary 1) and the finiteness of $\varphi_{\bar\ell}$ are explicit hypotheses, the decrease is pathwise (`hdec`), and $\varphi$ is only required to be in `InPhi_v2`. The prior bounds `hp0`, `hp1` enable the `absCont` field of `Setting`. `Dominates S (sandbox ℓbar) φ` is the paper's dominance relation on principal payoffs `outcome`.
-- source:
--   Koh and Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.5, Lemma 8 and its proof, pp. 63-64; Step 1 of the proof of Theorem 2

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

theorem lemma8_dominance_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsStopLevel S.G ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hlim : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hne : ¬ EquivMech S φ (sandbox ℓbar)) :
    Dominates S (sandbox ℓbar) φ := by sorry

end RobustTechReg
