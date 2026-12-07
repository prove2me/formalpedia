-- Prove2me | Theorems.hex_cf.hex_60.Thm_PvsNPInd_theorem4_paper
-- name    : PvsNPInd.theorem4_paper
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T21:15:23.039409+00:00
-- url     : https://prove2.me/theorems/cf60db95-a09c-569f-adb7-fcb37703257b
-- title:
--   GOAL — Theorem 4 (verbatim, unconditional): PA₁ ⊢ P ≠ NP iff the rate is Wainer-dominated
-- statement:
--   ## GOAL — Theorem 4 (verbatim, unconditional): PA₁ ⊢ P ≠ NP iff the rate is Wainer-dominated
--
--   **Statement.** For a language `SAT` and a canonical enumeration `M` of its class:
--
--   $$\mathrm{PA}_1 \vdash \text{``SAT} \notin \mathrm{P}\text{''} \;\Longleftrightarrow\; R_{\mathrm{SAT}}^{\mathrm{P}} \text{ is dominated by the Wainer hierarchy.}$$
--
--   i.e. `PA1 (NotInEnum SAT M) ↔ WDom (approxRate SAT M)` — with **no bridging
--   hypotheses**: the theorem is stated exactly as in the paper.
--
--   Verbatim (Theorem 4): *"PA₁ ⊢ P ≠ NP if and only if there exists $F_\alpha$
--   for $\alpha < \varepsilon_0$ in the Wainer hierarchy, that dominates the
--   approximation rate of SAT to P ($R^{\mathrm{SAT}}_{\mathrm{P}}$)."* (with the paper's
--   footnote: *"Note again that we refer here to our strong variation of PA₁ (See
--   section 3.1)."*)
--
--   **Why this has content.** The proof's two deep inputs are part of what the
--   theorem asserts, not assumptions: representation completeness (Lemma 2 +
--   Corollary 1: over PA₁ the separation is equivalent to the arithmetized
--   totality sentence of the rate) and the Kreisel–Wainer bridge (Lemma 1 [Wa70]
--   + Lemma 4: a function is provably recursive in PA₁ iff in PA iff it is
--   Wainer-dominated — the theorem that pins the extension of the abstract
--   predicate `ProvRecur`). Composed with the object-level Lemma 6
--   (`approxRate_total_iff`: the rate is total iff the language escapes the
--   enumerated class) and the soundness of PA₁, they are precisely the content
--   this goal supplies. Verbatim (proof, "Only-if:" direction): *"If
--   $R^{\mathrm{SAT}}_{\mathrm{P}}$ is not total then, by Lemma 6, P = NP. In such a case,
--   the soundness of PA₁ prevents it from proving the inequality. So assume
--   $R^{\mathrm{SAT}}_{\mathrm{P}}$ is a total function. If it isn't dominated by any function
--   in Wainer hierarchy, then by Lemma 1, PA₁ ⊬
--   "$R^{\mathrm{SAT}}_{\mathrm{P}}$ is complete". By Lemma 6, this implies that PA₁ ⊬
--   "P ≠ NP"."*
--
--   Modeling: the paper's "$F_\alpha$ for $\alpha < \varepsilon_0$ dominates the
--   rate" is our `WDom (approxRate SAT M)` (via `ProvRecur`, whose extension is
--   fixed by Wainer's theorem), and "$\mathrm{PA}_1 \vdash$ P ≠ NP" is `PA1
--   (NotInEnum SAT M)` for the canonical enumeration `M` of P. By Theorem 5 the
--   same characterization holds for every standard language and standard
--   complexity class — which is why the goal is stated with the binder `SAT`
--   standing for the paper's instance. Milestone 3 (Corollary 6) takes exactly
--   this equivalence as hypothesis `hT4`. (Replaces `PvsNPInd.theorem4_indep_iff_not_dominated`, which assumed both bridges as hypotheses `hRep`/`hKW` and thus followed by composing them; the old node is deprecated.)
-- source:
--   Ben-David–Halevi, Technion TR #699, Section 4, Theorem 4: "PA₁ ⊢ P ≠ NP if and only if there exists F_α for α < ε₀ in the Wainer hierarchy, that dominates the approximation rate of SAT to P"

import Definitions.hex_22.hex_12.Def_pvsnp_indep_core

namespace PvsNPInd

/-- **GOAL — Theorem 4 (verbatim, unconditional).** PA₁ proves "P ≠ NP" if and
only if the approximation rate of SAT by P is dominated by the Wainer hierarchy.

This is the paper's Theorem 4 exactly as stated, with no bridging hypotheses:
the two deep inputs of its proof are part of what the theorem asserts, not
assumptions. Representation completeness (Lemma 2 + Corollary 1: over PA₁ the
separation is equivalent to the arithmetized totality sentence of the rate) and
the Kreisel–Wainer bridge (Lemma 1 [Wa70] + Lemma 4: provably recursive in PA₁
iff in PA iff Wainer-dominated — the theorem that pins the extension of the
abstract predicate `ProvRecur`) composed with the object-level Lemma 6
(`approxRate_total_iff`) are precisely the content this goal supplies. -/
theorem theorem4_paper (SAT : ℕ → Bool) (M : ℕ → ℕ → Bool) :
    PA1 (NotInEnum SAT M) ↔ WDom (approxRate SAT M) := by
  sorry

end PvsNPInd
