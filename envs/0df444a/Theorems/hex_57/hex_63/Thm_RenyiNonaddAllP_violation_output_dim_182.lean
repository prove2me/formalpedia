-- Prove2me | Theorems.hex_57.hex_63.Thm_RenyiNonaddAllP_violation_output_dim_182
-- name    : RenyiNonaddAllP.violation_output_dim_182
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:17.560129+00:00
-- url     : https://prove2.me/theorems/5763c33e-f407-5172-b009-2729b1a404a7
-- title:
--   Section VI-B, closing statement: a channel pair with output dimension 182 violating additivity of $S^{\min}_1$
-- statement:
--   For output dimension $182$ there exist finite-dimensional channel pairs that violate additivity of the minimum output von Neumann entropy: there are $n\ge1$ and quantum channels $\Phi,\Psi:M_n\to M_{182}$ with $S^{\min}_1(\Phi\otimes\Psi)<S^{\min}_1(\Phi)+S^{\min}_1(\Psi)$.
--
--   Differences from the source:
--   - encoding: S^min_p(Φ) = min_ρ S_p(Φ(ρ)) → Smin p Φ = sInf of S_p(Φ ρ) over density matrices ρ; reason: nonempty (input dimension ≥ 1), bounded below by 0, attained by compactness; inf = min
--   - encoding: eigenvalues of a Hermitian matrix, S_p(ρ) = log Tr ρ^p/(1−p), S_1 = −Tr ρ log ρ → spec = real parts of the charpoly roots (with multiplicity); renyi p ρ = renyiM p (spec ρ) with Real.rpow and Real.negMulLog; reason: for Hermitian matrices the charpoly roots are the real eigenvalues with multiplicity; 0^p = 0 and 0 log 0 = 0 as in the source
--   - reading: "finite-dimensional channel pairs … for output dimension 182" → Φ, Ψ : M_n → M_182 with a common input dimension n ≥ 1; reason: the pairs (Φ_n, Φ̄_n) of the construction have output dimension 182 and a common input dimension n
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Section VI-B, closing statement, p. 13 (PDF 13)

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

/-- **Section VI-B, closing statement** (arXiv:2607.15210v2, p. 13). For output dimension `182`
there are finite-dimensional channel pairs violating additivity of the minimum output von Neumann
entropy: `S^min_1(Φ ⊗ Ψ) < S^min_1(Φ) + S^min_1(Ψ)` with `Φ, Ψ : M_n → M_182`. -/
theorem violation_output_dim_182 :
    ∃ (n : ℕ) (_ : 1 ≤ n) (Φ Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin 182) (Fin 182) ℂ),
      IsChannel Φ ∧ IsChannel Ψ ∧ Smin 1 (QFairEx.kronMap Φ Ψ) < Smin 1 Φ + Smin 1 Ψ := by sorry

end RenyiNonaddAllP
