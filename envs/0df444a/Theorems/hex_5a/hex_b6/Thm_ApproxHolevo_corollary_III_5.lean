-- Prove2me | Theorems.hex_5a.hex_b6.Thm_ApproxHolevo_corollary_III_5
-- name    : ApproxHolevo.corollary_III_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:28.011735+00:00
-- url     : https://prove2.me/theorems/5ab6e298-99cd-516e-95f3-9236b1a67170
-- title:
--   Corollary III.5: capacity bounds from approximate covariance (Pauli $\mathbf P$, Clifford $\mathbf C_n$, Heisenberg–Weyl Clifford $\mathbf C^{HW}_d$)
-- statement:
--   Let $\mathcal N:A\to B$ be a quantum channel with $|A|=|B|$.
--
--   (i) For $|A|=|B|=2$, $G=\mathbf P$ and $\varepsilon=\mathrm{cov}_{\mathbf P}(\mathcal N)$: $C(\mathcal N)\le\chi(\mathcal N_{\mathbf P})+2\varepsilon+g(\varepsilon)\le\chi(\mathcal N)+3\varepsilon+2g(\varepsilon)$.
--
--   (ii) For $|A|=|B|=2^n$, $G=\mathbf C_n$ and $\varepsilon=\mathrm{cov}_{\mathbf C_n}(\mathcal N)$: $C(\mathcal N)\le\chi(\mathcal N_{\mathbf C_n})+2n\varepsilon+g(\varepsilon)\le\chi(\mathcal N)+3n\varepsilon+2g(\varepsilon)$.
--
--   (iii) For $|A|=|B|=d$, $G=\mathbf C^{HW}_d$ and $\varepsilon=\mathrm{cov}_{\mathbf C^{HW}_d}(\mathcal N)$: $C(\mathcal N)\le\chi(\mathcal N_{\mathbf C^{HW}_d})+2\varepsilon\log d+g(\varepsilon)\le\chi(\mathcal N)+3\varepsilon\log d+2g(\varepsilon)$.
--
--   The groups act by the same representation on input and output; the twirls over $\mathbf C_n$ and $\mathbf C^{HW}_d$ average over the finite groups modulo phases.
--
--   Remark (not a difference): part (iii) is stated, as printed, for every $d$. The paper's proof uses the quoted claim [42] that $\mathbf C^{HW}_d$ is a unitary 2-design. That claim fails for composite $d$: conjugation preserves the spectrum up to a phase, so for $d=4$ the operator $X^2$ (eigenvalues $\pm1$, each twice) is never mapped to a multiple of $X$ (four distinct eigenvalues). For composite $d$ the printed proof therefore does not apply. No counterexample to the bound itself is known.
--
--   Differences from the source:
--   - reading: cov_G(N), the smallest ε ≥ 0 with ½‖N − N_G‖⋄ ≤ ε (Definition III.4) → ½‖N − N_G‖⋄; reason: the smallest such ε is the distance itself
--   - encoding: the "projective" Pauli group P = {1, X, Y, Z} → the twirl (1/4) Σ_{σ ∈ {1,X,Y,Z}} σ† N(σ · σ†) σ; reason: footnote 1: phases drop out under conjugation
--   - encoding: C_n = {U ∈ U(H_A) : U P_n U† = P_n} and C^HW_d, infinite as printed (all phase multiples), averaged by 1/|G| Σ_g → the average over the finite set of conjugation pairs (U·U†, U†·U) of the Clifford unitaries (unitaries mapping every Pauli string, resp. every X^a Z^b, to a multiple of one), i.e. over the group modulo phases; reason: footnote 1: the projective groups are finite and the twirl does not depend on the phase of the representative
--   - encoding: |A| = |B| = 2^n and |A| = |B| = d, n and d unrestricted → A = B = (Fin n → Fin 2) for every n ∈ ℕ, A = B = Fin d for every d ∈ ℕ; reason: the cases n = 0 and d ≤ 1 are one- or zero-dimensional and the bounds hold trivially
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: C(N) = lim_{n→∞} χ(N^{⊗n})/n (Eq. (7)) → capC N = sup_{n ≥ 1} χ(N^{⊗n})/n; reason: χ is superadditive, so by Fekete the limit exists and equals the supremum
--   - encoding: χ(N) = max over ensembles (Eq. (4)) → real sSup over finite ensembles of mixed states; reason: for a channel the set is nonempty, bounded by log|B| and the maximum is attained, so sup = max
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Corollary III.5, p. 8

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic
import Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Corollary III.5**, arXiv:1709.01111v3, p. 8. Let `N : A → B` be a channel with `|A| = |B|`.
(i) For `|A| = |B| = 2`, `G = P` and `ε = cov_P(N)`:
`C(N) ≤ χ(N_P) + 2ε + g(ε) ≤ χ(N) + 3ε + 2g(ε)`.
(ii) For `|A| = |B| = 2ⁿ`, `G = C_n` and `ε = cov_{C_n}(N)`:
`C(N) ≤ χ(N_{C_n}) + 2nε + g(ε) ≤ χ(N) + 3nε + 2g(ε)`.
(iii) For `|A| = |B| = d`, `G = C^HW_d` and `ε = cov_{C^HW_d}(N)`:
`C(N) ≤ χ(N_{C^HW_d}) + 2ε log d + g(ε) ≤ χ(N) + 3ε log d + 2g(ε)`.
The twirls over `C_n` and `C^HW_d` average over the finite groups modulo phases. -/
theorem corollary_III_5 :
    (∀ N : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsChannel N →
      capC N ≤ chi (twirlP N) + 2 * covParam N (twirlP N) + g (covParam N (twirlP N)) ∧
      chi (twirlP N) + 2 * covParam N (twirlP N) + g (covParam N (twirlP N)) ≤
        chi N + 3 * covParam N (twirlP N) + 2 * g (covParam N (twirlP N))) ∧
    (∀ (n : ℕ) (N : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →
        Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ), IsChannel N →
      capC N ≤ chi (twirlC n N) + 2 * n * covParam N (twirlC n N) +
          g (covParam N (twirlC n N)) ∧
      chi (twirlC n N) + 2 * n * covParam N (twirlC n N) + g (covParam N (twirlC n N)) ≤
        chi N + 3 * n * covParam N (twirlC n N) + 2 * g (covParam N (twirlC n N))) ∧
    (∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ), IsChannel N →
      capC N ≤ chi (twirlHW d N) + 2 * covParam N (twirlHW d N) * Real.logb 2 d +
          g (covParam N (twirlHW d N)) ∧
      chi (twirlHW d N) + 2 * covParam N (twirlHW d N) * Real.logb 2 d +
          g (covParam N (twirlHW d N)) ≤
        chi N + 3 * covParam N (twirlHW d N) * Real.logb 2 d +
          2 * g (covParam N (twirlHW d N))) := by sorry

end ApproxHolevo
