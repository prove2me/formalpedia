-- Prove2me | Theorems.hex_5f.hex_68.Thm_GaloisQudits_Review_trace_properties
-- name    : GaloisQudits.Review.trace_properties
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:46.507133+00:00
-- url     : https://prove2.me/theorems/5f685f29-3f9d-507f-9afa-ccabb4b1d599
-- title:
--   Sec. 2.1, Eqs. (9)-(11) — properties of the trace map (corrected: Eqs. (8), (11) typos)
-- statement:
--   Let $\mathbb F_q$ be a binary extension field, $q=2^s$, and $\operatorname{tr}:\mathbb F_q\to\mathbb F_2$ the field trace. Then:
--
--   1. the sum of Eq. (9) is $\mathbb F_2$-valued and equals the trace: for every $\eta\in\mathbb F_q$,
--   $$\eta+\eta^2+\eta^4+\cdots+\eta^{2^{s-1}}=\operatorname{tr}(\eta)\in\mathbb F_2\subseteq\mathbb F_q;$$
--   2. this sum is $\mathbb F_2$-linear: it is additive and commutes with $\mathbb F_2$-scalars;
--   3. $\operatorname{tr}(\eta^2)=\operatorname{tr}(\eta)$ for every $\eta$;
--   4. there are exactly $q$ $\mathbb F_2$-linear maps $\mathbb F_q\to\mathbb F_2$;
--   5. every $\mathbb F_2$-linear $f:\mathbb F_q\to\mathbb F_2$ has the form $f(\eta)=\operatorname{tr}(\gamma\eta)$ for a unique $\gamma\in\mathbb F_q$;
--   6. if $f^*:\mathbb F_q\to\mathbb F_2$ is $\mathbb F_2$-linear and not the zero map, then every $\mathbb F_2$-linear $g$ has the form $g(\eta)=f^*(\gamma\eta)$ for some $\gamma\in\mathbb F_q$.
--
--   Items 5-6 label the dual space of $\mathbb F_q$ by field elements. The syndrome and Claim 4 arguments rest on this labelling.
--
--   Differences from the source:
--   - encoding: F_q, q = 2^s, s ≥ 1 → any finite field F with Algebra (ZMod 2) F; reason: these are exactly the fields F_{2^s}, s = dim_{F_2} F ≥ 1; same instances
--   - encoding: tr defined by the sum of Eq. (9) → tr = Algebra.trace (ZMod 2) F; the Eq. (9) sum is traceSum, and clause 1 identifies them; reason: keeps the F_2-valuedness of Eq. (9) a claim rather than part of the definition
--   - correction: Eq. (8): f(c·η) = c·f(η) for c ∈ F_2 and η ∈ F_2 → F_2-linear maps F_q → F_2 (η ranges over F_q); reason: typo: the maps have domain F_q (p. 4, Eq. (7) and the sentence before it); η ∈ F_2 would not define linearity on F_q
--   - correction: Eq. (11): g(η) = f(γη) → g(η) = f*(γη); reason: typo: the sentence introduces the reference map f* and requires f* ≠ 0; f is not in scope
-- source:
--   A. Wills, A Review of Galois Qudits, arXiv:2605.18981v1, Sec. 2.1, Eqs. (7)-(11), pp. 4-5

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

set_option autoImplicit false

namespace GaloisQudits.Review

/-- Sec. 2.1, Eqs. (9)-(11) (arXiv:2605.18981v1, pp. 4-5): the sum of Eq. (9) is the `F₂`-valued
trace, it is `F₂`-linear and Frobenius-invariant, there are exactly `q` `F₂`-linear maps
`F_q → F₂`, each of the form `η ↦ tr(γη)` for a unique `γ`, and any nonzero reference map works. -/
theorem trace_properties {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] :
    (∀ η : F, algebraMap (ZMod 2) F (tr F η) = traceSum F η) ∧
    (∀ η₁ η₂ : F, traceSum F (η₁ + η₂) = traceSum F η₁ + traceSum F η₂) ∧
    (∀ (c : ZMod 2) (η : F), traceSum F (c • η) = c • traceSum F η) ∧
    (∀ η : F, tr F (η ^ 2) = tr F η) ∧
    Nat.card (F →ₗ[ZMod 2] ZMod 2) = Fintype.card F ∧
    (∀ f : F →ₗ[ZMod 2] ZMod 2, ∃! γ : F, ∀ η : F, f η = tr F (γ * η)) ∧
    (∀ fstar : F →ₗ[ZMod 2] ZMod 2, fstar ≠ 0 →
      ∀ g : F →ₗ[ZMod 2] ZMod 2, ∃ γ : F, ∀ η : F, g η = fstar (γ * η)) := by sorry

end GaloisQudits.Review
