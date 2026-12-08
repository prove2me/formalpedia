-- Prove2me | Theorems.hex_b0.hex_11.Thm_Turing1936_dedekind_fails
-- name    : Turing1936.dedekind_fails
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:34.817951+00:00
-- url     : https://prove2.me/theorems/b0115f8f-f1ae-591f-9757-df2975b9fb49
-- title:
--   §10 Dedekind's theorem fails for the computable numbers — some section of the computables has no computable cut
-- statement:
--   There is a propositional function $G$ of the computable numbers with (a) $G(\alpha)\ \&\ -G(\beta)$ for some computable $\alpha,\beta$ and (b) $G(\alpha)\ \&\ -G(\beta)\to\alpha<\beta$ for computable $\alpha,\beta$, such that no computable $\xi$ satisfies $G(\alpha)\to\alpha\le\xi$ and $-G(\alpha)\to\alpha\ge\xi$ for every computable $\alpha$.
--
--   Differences from the source:
--   - reading: 'Dedekind's theorem does not hold in the ordinary form if we replace "real" throughout by "computable"' → there is a section (a), (b) of the computable numbers without a computable cut ξ; reason: the ordinary form is (v) without its decidability hypothesis
--   - encoding: propositional function of the computable numbers → G : ℝ → Prop, only its values at computable numbers are used; reason: no instance changes
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, §10 Dedekind's theorem fails in the ordinary form for the computable numbers, p. 255

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# Turing (1936/37): `Turing1936.dedekind_fails`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- §10 (p. 255): Dedekind's theorem does not hold in the ordinary form if "real" is replaced
throughout by "computable": there is a property `G` of the computable numbers with
(a) `G(α) & −G(β)` for some computable `α`, `β` and (b) `G(α) & −G(β) → α < β`, for which no
computable `ξ` satisfies `G(α) → α ≤ ξ` and `−G(α) → α ≥ ξ` for all computable `α`. -/
theorem dedekind_fails :
    ∃ G : ℝ → Prop,
      (∃ a b : ℝ, ComputableNumber a ∧ ComputableNumber b ∧ G a ∧ ¬ G b) ∧
      (∀ a b : ℝ, ComputableNumber a → ComputableNumber b → G a → ¬ G b → a < b) ∧
      ¬ ∃ ξ : ℝ, ComputableNumber ξ ∧
        ∀ a : ℝ, ComputableNumber a → (G a → a ≤ ξ) ∧ (¬ G a → ξ ≤ a) := by sorry

end Turing1936
