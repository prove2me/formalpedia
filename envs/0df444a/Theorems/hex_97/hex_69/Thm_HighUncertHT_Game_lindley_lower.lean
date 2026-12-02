-- Prove2me | Theorems.hex_97.hex_69.Thm_HighUncertHT_Game_lindley_lower
-- name    : HighUncertHT.Game.lindley_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:28:37.957458+00:00
-- url     : https://prove2.me/theorems/97692ed5-cf20-5f3b-bfd8-558cd497b842
-- title:
--   Verification lower bound: $u(0)\le\mathbb E\int e^{-t}W^n_{\lfloor nt\rfloor}dt+\eta$
-- statement:
--   Verification lower bound for the discounted Lindley functional under the maximizing feedback control.
--
--   Let $u$ be a classical solution of (HJB) and let $\psi^{\ell n}:[0,\infty)\to\Pi^{\ell n}$ be measurable selectors as in (60): for $z\ge0$, $\psi^{\ell n}(z)\in\Pi^{\ell n}$ and
--   $$\bar H\big(u'(z),u''(z),b^{\psi^{\ell n}(z),\ell n},q^{\psi^{\ell n}(z)}\big)=H^{\ell n}(u'(z),u''(z)).$$
--   Let $W^n_k$ be the Lindley chain of §7 driven by the job sizes, and consider any admissible control $a^{*n}$ that chooses $\pi^{\ell n}_{k}=\psi^{\ell n}(W^n_{k-1})$, as in (61). Then for every $\eta>0$ there is $N$ such that for all $n\ge N$ and every such control,
--   $$u(0)\;\le\;\mathbb E\int_0^\infty e^{-t}\,W^n_{\lfloor nt\rfloor}\,dt+\eta .$$
--
--   This is the bound (56), $\liminf_n \mathbb E\int_0^\infty e^{-t}\hat W^{tot,n}_t\,dt\ge V(0)$, in Lindley-chain form (the chain is within $2n^{-1/2}$ of $\hat W^{tot,n}$ by (57)). It is the conclusion of the verification argument (62)–(67) of §7.
--
--   **Formalization Note** The feedback control is expressed through the platform definition `lindleyHist n m x`, which is $W^n_m$ computed from the history $x$; the expectation is a lower Lebesgue integral in $[0,\infty]$.
-- source:
--   Atar, Castiel, Shadmi, arXiv:2204.05733v1, §7, eq. (56) with the control (59)-(62), pp. 31-36

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_5f.hex_d3.Def_HighUncertHT_Game_HJB
import Definitions.hex_73.hex_35.Def_HighUncertHT_Game_Lindley

namespace HighUncertHT.Game

open MeasureTheory Filter

theorem lindley_lower {L : ℕ} (S : Setting L) (u : ℝ → ℝ) (hu : IsClassicalSolution S u)
    (ψ : ℕ → Fin L → ℝ → ProbabilityMeasure ℝ)
    (hψ : ∀ n : ℕ, 1 ≤ n → ∀ ℓ : Fin L, Measurable (ψ n ℓ) ∧
      (∀ z : ℝ, 0 ≤ z → ψ n ℓ z ∈ S.cls n ℓ) ∧
      ∀ z : ℝ, 0 ≤ z →
        Hbar (d1 u z) (d2 u z) (drift (ψ n ℓ z) (S.μ ℓ) n) (halfVar (ψ n ℓ z)) =
          Hpre S n ℓ (d1 u z) (d2 u z))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ g : AdversaryControl S n,
      (∀ m x ℓ, g.policy m x ℓ = ψ n ℓ (lindleyHist n m x)) →
        ENNReal.ofReal (u 0) ≤
          ∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-t) * lindley n ω ⌊(n : ℝ) * t⌋₊)) ∂g.law +
          ENNReal.ofReal η := by sorry

end HighUncertHT.Game
