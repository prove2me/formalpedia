-- Prove2me | Theorems.hex_75.hex_9c.Thm_FermiTrotter_proposition_13
-- name    : FermiTrotter.proposition_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:21.160977+00:00
-- url     : https://prove2.me/theorems/759c2b1d-b8d0-57a6-84e2-5c21f8c9e0b3
-- title:
--   Proposition 13 — Fourier-basis expectation $|\langle[\widetilde T,\dots[\widetilde T,\widetilde V]]\rangle|=n^p\eta/\pi+O(n^p)$
-- statement:
--   Let $\widetilde T,\widetilde V$ be as in (141) and $|\widetilde\psi_\eta\rangle,|\widetilde\phi_\eta\rangle$ as in (142). For every $p\ge1$ there is a constant $C$, depending only on $p$, with the following property. For every even $n=2m\ge2$ and every $1\le\eta\le n/2$, let $X=[\widetilde T,\dots[\widetilde T,\widetilde V]]$ with $p$ copies of $\widetilde T$. Then the expectation $|\langle\widetilde\psi_\eta|X|\widetilde\psi_\eta\rangle|$ ($p$ odd), resp. $|\langle\widetilde\phi_\eta|X|\widetilde\phi_\eta\rangle|$ ($p$ even), differs from $n^p\eta/\pi$ by at most $Cn^p$ (Eq. (143)).
--
--   Differences from the source:
--   - reading: = n^pη/π + O(n^p) → |value − n^pη/π| ≤ C n^p with C depending only on p, uniform in even n and 1 ≤ η ≤ n/2; reason: O(·) hides a constant depending only on p
--   - reading: n (Section 5: "we may without loss of generality assume that n is even") → n = 2m with 1 ≤ η ≤ m; reason: (141)–(142) use n/2; the paper restricts to even n here
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 13 (p. 34)

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_34.hex_eb.Def_FermiTrotter_Tightness

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 13** (p. 34; proof in Appendix C). Let `T̃`, `Ṽ` be as in (141) and
`|ψ̃_η⟩`, `|φ̃_η⟩` as in (142). For every `p ≥ 1` there is `C` (depending only on `p`) such
that for every even `n = 2m ≥ 2` and every `1 ≤ η ≤ n/2`,
`|⟨ψ̃_η|[T̃, … [T̃, Ṽ]]|ψ̃_η⟩|` (`p` odd), resp. `|⟨φ̃_η|[T̃, … [T̃, Ṽ]]|φ̃_η⟩|` (`p` even), with
`p` copies of `T̃`, equals `n^p η/π + O(n^p)` (Eq. (143)): it differs from `n^p η/π` by at most
`C n^p`. -/
theorem proposition_13 (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ m η : ℕ, 1 ≤ η → η ≤ m →
      |‖⟪(if Odd p then psiTilde (2 * m) η else phiTilde (2 * m) η),
          act (adIter (fourierT (2 * m)) p (fourierV (2 * m)))
            (if Odd p then psiTilde (2 * m) η else phiTilde (2 * m) η)⟫_ℂ‖ -
        (2 * m : ℝ) ^ p * η / Real.pi| ≤ C * (2 * m : ℝ) ^ p := by sorry

end FermiTrotter
