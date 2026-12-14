-- Prove2me | Theorems.hex_75.hex_e6.Thm_HaagEntropic_eq_19
-- name    : HaagEntropic.eq_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:25.118216+00:00
-- url     : https://prove2.me/theorems/75e6df25-b7cd-5d46-b7d5-ae9cfb315082
-- title:
--   Eq. (19) — $I(D_m:D_n^c\mid A_{m,n})_\omega=2(S_{n+m}-S_{n-m})$ on a translation-invariant chain
-- statement:
--   Let $\omega$ be a translation-invariant pure state on $A_{\mathbb Z}$ and $m\le n$. With $D_m=(-m,m]$, $A_{m,n}=(-n,-m]$, $B_{m,n}=(m,n]$ and the conditional mutual information of Eq. (4),
--   $$I(D_m:D_n^c\mid A_{m,n})_\omega=S((-n,m])_\omega-S((-n,-m])_\omega+S((-m,n])_\omega-S((m,n])_\omega=2(S_{n+m}-S_{n-m}).$$
--
--   Differences from the source:
--   - generalization: local dimension d ≥ 2 (opening of Section 2, p. 4) → any d; reason: for d = 1 the algebra is ℂ and the statement holds trivially, for d = 0 there is no state; specializes to d ≥ 2
--   - encoding: states on the quasi-local C*-algebra ⊗_Λ M_d(ℂ) and its GNS representation → compatible families of states on the local matrix algebras A_S (S finite) and compatible unital *-representations; M_X = bicommutant of ⋃_{S ⊆ X finite} π(A_S); reason: a state / representation of the norm closure is determined by, and determines, such a compatible family; bicommutants ignore norm closure
--   - encoding: S(X)_ω := S(M_X)_Ω for a finite region X → von Neumann entropy (natural log) of the density matrix of ω restricted to A_X; reason: π restricted to the simple algebra A_X is a faithful representation onto M_X and ω_X = ⟨Ω, π(·) Ω⟩; same value
-- source:
--   arXiv:2609.13550v2, Eq. (19), p. 7 (PDF page 7)

import Mathlib
import Definitions.hex_18.hex_c8.Def_HaagEntropic_Spin
import Definitions.hex_7e.hex_9c.Def_HaagEntropic_Chain

/-!
Eq. (19) of Liu and van Luijk, arXiv:2609.13550v2, p. 7.
-/

namespace HaagEntropic

/-- Eq. (19) (p. 7): for a translation-invariant pure state `ω` on `A_ℤ` and `m ≤ n`,
`I(D_m : D_nᶜ | A_{m,n})_ω = S((−n, m]) − S((−n, −m]) + S((−m, n]) − S((m, n]) = 2 (S_{n+m} − S_{n−m})`. -/
theorem eq_19 {d : ℕ} (ω : QLState ℤ d) (hpure : ω.IsPure) (hti : IsTranslationInvariant ω)
    (m n : ℕ) (hmn : m ≤ n) :
    cmiChain ω m n =
        localEntropy ω (Finset.Ioc (-(n : ℤ)) m) - localEntropy ω (Finset.Ioc (-(n : ℤ)) (-(m : ℤ)))
          + localEntropy ω (Finset.Ioc (-(m : ℤ)) n) - localEntropy ω (Finset.Ioc (m : ℤ) n) ∧
      cmiChain ω m n = 2 * (chainEntropy ω (n + m) - chainEntropy ω (n - m)) := by sorry

end HaagEntropic
