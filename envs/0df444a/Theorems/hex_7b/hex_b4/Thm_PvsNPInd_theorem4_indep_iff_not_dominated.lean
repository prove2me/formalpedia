-- Prove2me | Theorems.hex_7b.hex_b4.Thm_PvsNPInd_theorem4_indep_iff_not_dominated
-- name    : PvsNPInd.theorem4_indep_iff_not_dominated
-- status  : Open
-- author  : @LG
-- created : 2026-12-04T23:32:30.388507+00:00
-- url     : https://prove2.me/theorems/7bb4f95c-34f2-5abd-affc-ed944a2ca715
-- title:
--   GOAL — Theorem 4: PA₁ ⊢ P ≠ NP iff the approximation rate of SAT by P is Wainer-dominated
-- statement:
--   ## GOAL — Theorem 4: PA₁ proves "P ≠ NP" iff the rate is Wainer-dominated
--
--   **Statement.** For a language `SAT` and a canonical enumeration `M` of its
--   class: under representation completeness (`hRep : PA1 (NotInEnum SAT M) ↔ PA1
--   (TotSent (approxRate SAT M))`, the paper's Lemma 2 + Corollary 1) and the
--   Kreisel–Wainer bridge (`hKW : ∀ f, PA1 (TotSent f) ↔ WDom f`, Lemma 1 [Wa70] +
--   Lemma 4),
--
--   $$\mathrm{PA}_1 \vdash \text{"SAT} \notin \mathrm{P}\text{"} \iff R_{\mathrm{SAT}}^{\mathrm{P}} \text{ is dominated by the Wainer hierarchy.}$$
--
--   Verbatim (Theorem 4): *"PA₁ ⊢ P ≠ NP if and only if there exists $F_\alpha$
--   for $\alpha < \varepsilon_0$ in the Wainer hierarchy, that dominates the
--   approximation rate of SAT to P ($R^{\mathrm{SAT}}_{\mathrm{P}}$)."* (with the
--   paper's footnote: *"Note again that we refer here to our strong variation of
--   PA₁ (See section 3.1)."*)
--
--   Verbatim (abstract): *"If, using any known mathematical paradigm, P ≠ NP can
--   be shown to be independent of Peano Arithmetic, then NP has
--   extremely-close-to-polynomial deterministic time upper bounds. In particular,
--   in such a case, there is a DTIME($n^{\log\log n}$) algorithm that computes SAT
--   correctly on infinitely many huge intervals of input lengths."*
--
--   Verbatim (proof, "Only-if:" direction): *"If $R^{\mathrm{SAT}}_{\mathrm{P}}$ is
--   not total then, by Lemma 6, P = NP. In such a case, the soundness of PA₁
--   prevents it from proving the inequality. So assume
--   $R^{\mathrm{SAT}}_{\mathrm{P}}$ is a total function. If it isn't dominated by
--   any function in Wainer hierarchy, then by Lemma 1, PA₁ ⊬
--   "$R^{\mathrm{SAT}}_{\mathrm{P}}$ is complete". By Lemma 6, this implies that
--   PA₁ ⊬ "P ≠ NP"."*
--
--   Modeling: the paper's "$F_\alpha$ for $\alpha < \varepsilon_0$ dominates the
--   rate" is our `WDom (approxRate SAT M)` (via `ProvRecur`, whose extension is
--   fixed by Wainer's theorem), and "$\mathrm{PA}_1 \vdash$ P ≠ NP" is `PA1
--   (NotInEnum SAT M)` for the canonical enumeration `M` of P. By Theorem 5 the
--   same characterization holds for every standard language and standard
--   complexity class — which is why the goal is stated with the binder `SAT`
--   standing for the paper's instance.
--
--   Proof strategy: compose the two hypotheses. (⇐) given `WDom (approxRate SAT
--   M)`, `hKW` gives `PA1 (TotSent (approxRate SAT M))`, and `hRep` gives `PA1
--   (NotInEnum SAT M)`. (⇒) symmetric. The item is exact: `Iff.trans hRep (hKW _)`.
-- source:
--   Ben-David–Halevi, Technion TR #699, Section 4, Theorem 4: "PA₁ ⊢ P ≠ NP if and only if there exists F_α for α < ε₀ in the Wainer hierarchy, that dominates the approximation rate of SAT to P"

import Definitions.hex_22.hex_12.Def_pvsnp_indep_core

namespace PvsNPInd

/-- **GOAL — Theorem 4.** PA₁ proves "P ≠ NP" if and only if the approximation rate
of SAT by P is dominated by the Wainer hierarchy.

Here "P ≠ NP" is `NotInEnum SAT M` for a canonical enumeration `M` of P (paper's
Section 3.2: DESC(i) computable in linear time, `M i` runs at most `n^(log i)`
steps), and the two bridging hypotheses are the paper's cited deep inputs:
`hRep` is representation completeness (Lemma 2 and Corollary 1 — over PA₁ the
separation is equivalent to the arithmetized totality sentence of the rate),
and `hKW` is the Kreisel–Wainer bridge (Lemma 1 [Wa70] with Lemma 4 — a function
is provably recursive in PA₁ iff in PA iff it is Wainer-dominated). By Theorem 5
the same characterization holds for every standard language and standard
complexity class. -/
theorem theorem4_indep_iff_not_dominated (SAT : ℕ → Bool) (M : ℕ → ℕ → Bool)
    (hRep : PA1 (NotInEnum SAT M) ↔ PA1 (TotSent (approxRate SAT M)))
    (hKW : ∀ f, PA1 (TotSent f) ↔ WDom f) :
    PA1 (NotInEnum SAT M) ↔ WDom (approxRate SAT M) := by
  sorry

end PvsNPInd
