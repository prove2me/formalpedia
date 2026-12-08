-- Prove2me | Theorems.hex_c3.hex_b3.Thm_MeloNoisyFermion_remark_1
-- name    : MeloNoisyFermion.remark_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:59.804301+00:00
-- url     : https://prove2.me/theorems/c3b35f27-b28c-573b-878e-7843332f1012
-- title:
--   Remark 1 — every convex-Gaussian state is a convex combination of at most $2^{2m}$ pure Gaussian states
-- statement:
--   Every convex-Gaussian state of $m$ modes is a convex combination of at most $2^{2m}$ pure Gaussian states.
--
--   Differences from the source:
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: convex combinations Σ_i p_i σ_i of pure Gaussian states (Definition 1, p. 5) → finite convex combinations: ∃ k, ∃ w : Fin k → ℝ, σ : Fin k → Op m with w ≥ 0, Σ w = 1, σ_j pure Gaussian, ρ = Σ w_j σ_j; reason: Definition 1 is a finite sum Σ_i p_i σ_i; Remark 1 bounds the number of terms by 2^{2m}
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Remark 1, p. 5

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Remark 1** (arXiv:1208.5334v3, p. 5): every convex-Gaussian state is a convex combination
of at most `2^{2m}` pure Gaussian states. -/
theorem remark_1 {m : ℕ} (ρ : Op m) (hρ : IsConvexGaussian ρ) :
    ∃ k ≤ 2 ^ (2 * m), HasGaussDecomp k ρ := by sorry

end MeloNoisyFermion
