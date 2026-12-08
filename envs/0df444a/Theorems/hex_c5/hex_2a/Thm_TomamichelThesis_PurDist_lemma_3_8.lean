-- Prove2me | Theorems.hex_c5.hex_2a.Thm_TomamichelThesis_PurDist_lemma_3_8
-- name    : TomamichelThesis.PurDist.lemma_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:29.885507+00:00
-- url     : https://prove2.me/theorems/c52ac790-782f-570f-bcd3-d9aa4d40b2f4
-- title:
--   Lemma 3.8 — $P(\rho,\Pi\rho\Pi)\le\sqrt{2\operatorname{tr}(\Pi^\perp\rho)-\operatorname{tr}(\Pi^\perp\rho)^2}$ for a projector $\Pi$
-- statement:
--   Let $\rho\in\mathcal S_\le(\mathcal H)$ and let $\Pi\in\mathcal P(\mathcal H)$ be a projector ($\Pi\ge0$, $\Pi^2=\Pi$). Then
--   $$P(\rho,\Pi\rho\Pi)\le\sqrt{2\operatorname{tr}(\Pi^\perp\rho)-\operatorname{tr}(\Pi^\perp\rho)^2},$$
--   where $\Pi^\perp:=\mathbb 1-\Pi$ is the complement of $\Pi$ on $\mathcal H$. The case $\Pi\rho\Pi=0$ is included, with $P$ evaluated by Definitions 3.2 and 3.3 as written.
--
--   Differences from the source:
--   - generalization: P(ρ, ΠρΠ), defined in Definitions 3.2–3.3 for ΠρΠ ∈ S≤(H) → the bound for every projector, including ΠρΠ = 0 (outside S≤), with F evaluated by the supremum (3.5) verbatim; reason: when ΠρΠ ≠ 0 it lies in S≤(H) and the statement is the source's; when ΠρΠ = 0 the supremum (3.5) equals √(1 − tr ρ) (normalized extensions ρ ⊕ (1 − tr ρ), 0 ⊕ 1 attain it), so P = √(tr ρ) ≤ √(2 tr ρ − (tr ρ)²) since tr ρ ≤ 1; the source does not exclude this case explicitly
--   - encoding: finite-dimensional Hilbert spaces H, H′ (Section 3.2, p. 47; Section 2.2, p. 34); S≤(H) = {ρ ∈ P(H) : 0 < tr ρ ≤ 1} (p. 35) → H = ℂ^n, H′ = ℂ^m for finite index types n, m; H ⊗ H′ = ℂ^(n × m); operators are complex matrices; ρ ∈ S≤(H) is IsSubNormalized ρ (PosSemidef, 0 < Re tr ρ ≤ 1); √· and ‖·‖₁ by the continuous functional calculus; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n and the trace of a positive operator is real; same instances
--   - encoding: projector Π ∈ P(H) → Pr.PosSemidef ∧ Pr * Pr = Pr; reason: P(H) is the set of positive semidefinite operators; a positive idempotent is an orthogonal projector; same instances
-- source:
--   arXiv:1203.2142v2, Lemma 3.8, p. 53

import Mathlib
import Definitions.hex_51.hex_f9.Def_TomamichelThesis_PurDist_IsSubNormalized
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- **Lemma 3.8**, Tomamichel, arXiv:1203.2142v2, p. 53. Let `ρ ∈ S≤(H)` and let `Π ∈ P(H)` be a
projector (`Π ≥ 0`, `Π² = Π`). Then `P(ρ, ΠρΠ) ≤ √(2 tr(Π⊥ρ) − tr(Π⊥ρ)²)`, where
`Π⊥ := 1 − Π`. The statement includes the case `ΠρΠ = 0`, where `P` is evaluated by
Definitions 3.2–3.3 verbatim. -/
theorem lemma_3_8 {n : Type} [Fintype n] [DecidableEq n] (ρ Pr : Matrix n n ℂ)
    (hρ : IsSubNormalized ρ) (hPr : Pr.PosSemidef) (hPr2 : Pr * Pr = Pr) :
    TomamichelThesis.Smooth.purifiedDist ρ (Pr * ρ * Pr) ≤
      Real.sqrt (2 * ((1 - Pr) * ρ).trace.re - ((1 - Pr) * ρ).trace.re ^ 2) := by sorry

end TomamichelThesis.PurDist
