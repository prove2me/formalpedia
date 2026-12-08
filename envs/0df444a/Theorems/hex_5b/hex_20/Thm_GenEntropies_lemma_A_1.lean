-- Prove2me | Theorems.hex_5b.hex_20.Thm_GenEntropies_lemma_A_1
-- name    : GenEntropies.lemma_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:58.133219+00:00
-- url     : https://prove2.me/theorems/5b2064c9-bcd9-50c5-b1e5-95594baf0b37
-- title:
--   Lemma A.1: $\max_{0\le P\le1}\mathrm{Tr}P(\rho-\sigma)=\frac12\|\rho-\sigma\|_1+\frac12(\mathrm{Tr}\rho-\mathrm{Tr}\sigma)$ (corrected: (88) only if $\mathrm{Tr}\sigma\le\mathrm{Tr}\rho$)
-- statement:
--   For $\rho,\sigma\in\mathcal S_\le(\mathcal H)$: (i) $\max_{0\le P\le1}\operatorname{Tr}P(\rho-\sigma)=\tfrac12\|\rho-\sigma\|_1+\tfrac12(\operatorname{Tr}\rho-\operatorname{Tr}\sigma)$; (ii) if $\operatorname{Tr}\sigma\le\operatorname{Tr}\rho$, $\max_{0\le P\le1}\operatorname{Tr}P(\rho-\sigma)=D(\rho,\sigma)$ (Eq. (88)); (iii) $\max_{0\le P\le1}|\operatorname{Tr}P(\rho-\sigma)|=D(\rho,\sigma)$.
--
--   Differences from the source:
--   - correction: max_{0≤P≤I} Tr[P(ρ − σ)] = D(ρ, σ) for all ρ, σ ∈ S≤(H) (88) → (i) the exact value ½‖ρ − σ‖₁ + ½(Tr ρ − Tr σ); (ii) (88) under Tr σ ≤ Tr ρ; (iii) max_P |Tr P(ρ − σ)| = D(ρ, σ); reason: (88) is false when Tr ρ < Tr σ: ρ = ½|0⟩⟨0|, σ = |0⟩⟨0| give max_P Tr P(ρ − σ) = 0 (P = 0) but D(ρ, σ) = ½; the proof's "otherwise interchange the states" does not apply since the left side is not symmetric; Lemma A.2 only uses max_P Tr P(ρ − σ) ≤ D(ρ, σ), which (i) gives
--   - encoding: max → IsGreatest of the set of values over tests 0 ≤ P ≤ 1; reason: "is the maximum": attained and an upper bound
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Lemma A.1, p. 15

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Lemma A.1, arXiv:1211.3141v2, p. 15 (corrected). For `ρ, σ ∈ S≤(H)`:
(i) `max_{0 ≤ P ≤ 1} Tr P(ρ − σ) = ½‖ρ − σ‖₁ + ½(Tr ρ − Tr σ)`;
(ii) if `Tr σ ≤ Tr ρ`, `max_{0 ≤ P ≤ 1} Tr P(ρ − σ) = D(ρ, σ)` (Eq. (88));
(iii) `max_{0 ≤ P ≤ 1} |Tr P(ρ − σ)| = D(ρ, σ)`. -/
theorem lemma_A_1 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsSubState ρ) (hσ : IsSubState σ) :
    IsGreatest {t : ℝ | ∃ P : Matrix d d ℂ, IsTest P ∧ t = (P * (ρ - σ)).trace.re}
        (traceNorm (ρ - σ) / 2 + (ρ.trace.re - σ.trace.re) / 2) ∧
      (σ.trace.re ≤ ρ.trace.re →
        IsGreatest {t : ℝ | ∃ P : Matrix d d ℂ, IsTest P ∧ t = (P * (ρ - σ)).trace.re}
          (genTraceDist ρ σ)) ∧
      IsGreatest {t : ℝ | ∃ P : Matrix d d ℂ, IsTest P ∧ t = |(P * (ρ - σ)).trace.re|}
        (genTraceDist ρ σ) := by sorry

end GenEntropies
