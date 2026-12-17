-- Prove2me | Theorems.hex_b9.hex_eb.Thm_StableFairRandom_lemma_3_7
-- name    : StableFairRandom.lemma_3_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:58:38.721576+00:00
-- url     : https://prove2.me/theorems/b9ebd7d9-a7f8-58f9-a22f-29338a7f8799
-- title:
--   Lemma 3.7 — an expanded-cap choice change raises coordinate a via an improving or neutral exchange
-- statement:
--   Let $g:\mathbb Z^A\to\mathbb R\cup\{-\infty\}$ be M♮-concave with $0\in\mathrm{dom}(g)\subseteq\{0,1,\dots,q\}^A$, and let $\widetilde C$ be its induced choice function. For $\zeta\in\mathbb R^A_+$ and $a\in A$, let $\zeta'=\widetilde C(\zeta\vee q\chi_a)$, and suppose that $\widetilde C(\zeta)=\zeta$ and $\zeta\ne\zeta'$. Then $\zeta'_a>\zeta_a$. Moreover, there exist $a'\in A\cup\{\varnothing\}$ and $\varepsilon_0>0$ such that (i) $\bar g(\zeta+\varepsilon(\chi_a-\chi_{a'}))>\bar g(\zeta)$ for all $\varepsilon\in(0,\varepsilon_0]$, or (ii) $\bar g(\zeta+\varepsilon(\chi_a-\chi_{a'}))=\bar g(\zeta)$ for all $\varepsilon\in(0,\varepsilon_0]$ and $\zeta_{a'}>\zeta_a$ if $a'\in A$.
--
--   Differences from the source:
--   - encoding: $a'\in A\cup\{\varnothing\}$ with $\chi_\varnothing=0$ → `a' : Option A` with `chiOpt none = 0`; reason: Lean convention; same instances
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Lemma 3.7, p. 11

import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_71.hex_64.Def_ConstrainedTrading_concaveExt
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak

namespace StableFairRandom

open ConstrainedTrading

/-- **Lemma 3.7** (Imamura and Kawase, arXiv:2606.18574v2, Lemma 3.7, p. 11). Let
`g : ℤ^A → ℝ ∪ {−∞}` be M♮-concave with `0 ∈ dom(g) ⊆ {0,1,…,q}^A` and `C̃` its induced
choice function. For `ζ ∈ ℝ^A_+` and `a ∈ A` let `ζ′ = C̃(ζ ∨ qχ_a)`, and suppose
`C̃(ζ) = ζ` and `ζ ≠ ζ′`. Then `ζ′_a > ζ_a`. Moreover there exist `a′ ∈ A ∪ {∅}` and `ε₀ > 0`
such that (i) `ḡ(ζ + ε(χ_a − χ_{a′})) > ḡ(ζ)` for all `ε ∈ (0, ε₀]`, or (ii)
`ḡ(ζ + ε(χ_a − χ_{a′})) = ḡ(ζ)` for all `ε ∈ (0, ε₀]` and `ζ_{a′} > ζ_a` if `a′ ∈ A`.

**Formalization Note.** `ḡ` is `concaveExt g` (value `−∞` off `conv dom g`, including at
vectors with a negative coordinate); `a′ : Option A` with `χ_∅ = 0` (`chiOpt none = 0`). -/
theorem lemma_3_7 {A : Type*} [Fintype A] [DecidableEq A] (q : ℕ) (hq : 0 < q)
    (g : (A → ℤ) → WithBot ℝ) (hg : MNatConcave g) (h0 : g 0 ≠ ⊥) (hdom : DomInBox q g)
    (ζ : A → ℝ) (hζ : 0 ≤ ζ) (a : A) (hfix : inducedChoice g ζ = ζ)
    (hne : ζ ≠ inducedChoice g (ζ ⊔ Pi.single a (q : ℝ))) :
    ζ a < inducedChoice g (ζ ⊔ Pi.single a (q : ℝ)) a ∧
    ∃ a' : Option A, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ((∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          concaveExt g ζ < concaveExt g (ζ + ε • (chiOpt (some a) - chiOpt a'))) ∨
        ((∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            concaveExt g (ζ + ε • (chiOpt (some a) - chiOpt a')) = concaveExt g ζ) ∧
          ∀ b, a' = some b → ζ a < ζ b)) := by sorry

end StableFairRandom
