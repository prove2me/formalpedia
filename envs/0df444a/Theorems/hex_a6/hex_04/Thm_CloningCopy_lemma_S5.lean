-- Prove2me | Theorems.hex_a6.hex_04.Thm_CloningCopy_lemma_S5
-- name    : CloningCopy.lemma_S5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:03.551772+00:00
-- url     : https://prove2.me/theorems/a604ca4c-bf0d-5b32-bdbc-18b24f6d2d39
-- title:
--   Lemma S5 — symmetry reduction to a unitary-covariant, permutation-invariant CPTP cloner
-- statement:
--   Let $d,N,M\ge0$ and let $\mathcal T:\mathrm{End}((\mathbb C^d)^{\otimes N})\to\mathrm{End}((\mathbb C^d)^{\otimes(N+M)})$ be a CPTP map. There is a CPTP map $\bar{\mathcal T}$ of the same type that is unitary-covariant (Eq. (S12)) and permutation-invariant (Eq. (S13)) such that, for every $r$,
--
--   $$\inf_{\rho:\,\mathrm{rank}\,\rho\le r}F(\rho^{\otimes(N+M)},\mathcal T(\rho^{\otimes N}))\ \le\ \inf_{\rho:\,\mathrm{rank}\,\rho\le r}F(\rho^{\otimes(N+M)},\bar{\mathcal T}(\rho^{\otimes N})),$$
--
--   stated as: every real $c$ with $c\le F(\rho^{\otimes(N+M)},\mathcal T(\rho^{\otimes N}))$ for all states $\rho$ of rank at most $r$ also satisfies $c\le F(\rho^{\otimes(N+M)},\bar{\mathcal T}(\rho^{\otimes N}))$ for all such $\rho$. Here $F$ is the squared Uhlmann fidelity.
--
--   Differences from the source:
--   - reading: "there exists a unitary-covariant and permutation-invariant map T̄" (for a cloning map T) → T CPTP (QAlgorithms.IsChannel) and T̄ CPTP; reason: cloning maps are CPTP (Section S2); the proof builds T̄ by (S15), (S21), (S25) and calls each a 'well-defined … CPTP map'
--   - encoding: inf over rank-≤r states ≤ inf over rank-≤r states (S14) → every lower bound c of T's fidelities on states of rank ≤ r is a lower bound of T̄'s; reason: equivalent (inf ≥ c iff every element ≥ c); avoids the junk value of a real sInf
--   - encoding: permutation invariance (S13): input and output conditions separately → MixedCloning.Optimal.PermInvariant: B_π T(A_σ X A_σ†) B_π† = T(X) for all σ, π; reason: equivalent: take π = id or σ = id; conversely compose the two conditions
--   - generalization: T̄ for the given r → one T̄ that works for every r simultaneously; reason: the map (S25) does not depend on r; fixing r gives the source statement
-- source:
--   Jeon, Sohn, Oh, Optimal copy complexity of quantum state cloning, arXiv:2608.24484v1, Supplemental Material, Lemma S5, p. 4

import Mathlib
import Definitions.hex_22.hex_e6.Def_CloningCopy_Cloning

noncomputable section

open MixedCloning.Optimal
open scoped Matrix ComplexOrder

namespace CloningCopy

attribute [local instance] Classical.propDecidable

/-- Lemma S5 (Supplemental Material, p. 4; PDF 10), symmetry reduction: for every CPTP cloning map
`T : End((ℂ^d)^{⊗N}) → End((ℂ^d)^{⊗(N+M)})` there is a unitary-covariant and permutation-invariant
CPTP map `T̄` whose worst-case fidelity over states of rank at most `r` is no smaller (for every `r`):
every lower bound `c` on `F(ρ^{⊗(N+M)}, T(ρ^{⊗N}))` over states of rank `≤ r` is a lower bound for `T̄`. -/
theorem lemma_S5 (d N M : ℕ) (T : Cloner d N (N + M)) (hT : QAlgorithms.IsChannel T) :
    ∃ T' : Cloner d N (N + M), QAlgorithms.IsChannel T' ∧ UnitaryCovariant T' ∧
      PermInvariant d N (N + M) T' ∧
      ∀ (r : ℕ) (c : ℝ),
        (∀ ρ : Op (Fin d), IsState ρ → ρ.rank ≤ r →
          c ≤ fidelity (tensorPower (N + M) ρ) (T (tensorPower N ρ))) →
        ∀ ρ : Op (Fin d), IsState ρ → ρ.rank ≤ r →
          c ≤ fidelity (tensorPower (N + M) ρ) (T' (tensorPower N ρ)) := by sorry

end CloningCopy
