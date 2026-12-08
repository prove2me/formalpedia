-- Prove2me | Theorems.hex_ba.hex_b3.Thm_RenyiNonaddAllP_theorem_I_1
-- name    : RenyiNonaddAllP.theorem_I_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:23.124214+00:00
-- url     : https://prove2.me/theorems/bab35874-a7f4-5888-84b8-611f6e62bc30
-- title:
--   Theorem I.1: for every $p>0$ there are finite-dimensional channels with $S^{\min}_p(\Phi\otimes\Psi)<S^{\min}_p(\Phi)+S^{\min}_p(\Psi)$
-- statement:
--   For every real $p>0$ there exist $n_1,k_1,n_2,k_2\ge1$ and quantum channels $\Phi:M_{n_1}\to M_{k_1}$, $\Psi:M_{n_2}\to M_{k_2}$ such that
--   $$S^{\min}_p(\Phi\otimes\Psi)<S^{\min}_p(\Phi)+S^{\min}_p(\Psi),\qquad(6)$$
--   where $S^{\min}_p$ is the minimum over all input density matrices (for $\Phi\otimes\Psi$ including entangled ones) of the $p$-Rényi entropy in nats, $S_1$ the von Neumann entropy.
--
--   Differences from the source:
--   - encoding: S^min_p(Φ) = min_ρ S_p(Φ(ρ)) → Smin p Φ = sInf of S_p(Φ ρ) over density matrices ρ; reason: nonempty (input dimension ≥ 1), bounded below by 0, attained by compactness; inf = min
--   - encoding: eigenvalues of a Hermitian matrix, S_p(ρ) = log Tr ρ^p/(1−p), S_1 = −Tr ρ log ρ → spec = real parts of the charpoly roots (with multiplicity); renyi p ρ = renyiM p (spec ρ) with Real.rpow and Real.negMulLog; reason: for Hermitian matrices the charpoly roots are the real eigenvalues with multiplicity; 0^p = 0 and 0 log 0 = 0 as in the source
--   - encoding: finite-dimensional quantum channels Φ, Ψ → ℂ-linear maps Matrix (Fin n) (Fin n) ℂ →ₗ Matrix (Fin k) (Fin k) ℂ with PSD Choi matrix and trace preservation, dimensions ≥ 1; reason: Choi's theorem: CP ⇔ Choi matrix PSD; positive dimensions exclude the empty input space, on which S^min would be the junk value 0
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Theorem I.1, p. 2 (PDF 2)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Theorem I.1** (arXiv:2607.15210v2, p. 2). For every `p > 0` there exist finite-dimensional
quantum channels `Φ, Ψ` with `S^min_p(Φ ⊗ Ψ) < S^min_p(Φ) + S^min_p(Ψ)` (6). -/
theorem theorem_I_1 (p : ℝ) (hp : 0 < p) :
    ∃ (n₁ k₁ n₂ k₂ : ℕ) (_ : 1 ≤ n₁) (_ : 1 ≤ k₁) (_ : 1 ≤ n₂) (_ : 1 ≤ k₂)
      (Φ : Matrix (Fin n₁) (Fin n₁) ℂ →ₗ[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ)
      (Ψ : Matrix (Fin n₂) (Fin n₂) ℂ →ₗ[ℂ] Matrix (Fin k₂) (Fin k₂) ℂ),
      IsChannel Φ ∧ IsChannel Ψ ∧ Smin p (QFairEx.kronMap Φ Ψ) < Smin p Φ + Smin p Ψ := by sorry

end RenyiNonaddAllP
