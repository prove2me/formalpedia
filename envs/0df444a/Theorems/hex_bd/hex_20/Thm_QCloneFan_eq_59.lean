-- Prove2me | Theorems.hex_bd.hex_20.Thm_QCloneFan_eq_59
-- name    : QCloneFan.eq_59
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:08.100428+00:00
-- url     : https://prove2.me/theorems/bd206fed-6f51-5cc2-a3bc-afd3e140e1f9
-- title:
--   Eq. (59) — single-copy fidelity (N(M+d) + M − N)/(M(N+d)) of Werner's N → M cloner
-- statement:
--   For `d ≥ 2`, `1 ≤ N ≤ M` (`M = N + k`) and every unit `ψ ∈ ℂ^d`, every single copy of Werner's output (57) has fidelity `⟨ψ|ρ_i|ψ⟩ = (N(M+d) + M − N)/(M(N+d))`.
--
--   Differences from the source:
--   - reading: single copy fidelity, written for the first copy → the fidelity of every copy i; reason: ρ_out lies on the symmetric subspace, so all copies coincide (pp. 19-20)
--   - encoding: N ≤ M → M = N + k, k ≥ 0; reason: no natural-number subtraction
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.B, Eq. (59), p. 20

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.B, Eq. (59)** (arXiv:1301.2956v4, p. 20; Werner). For `d ≥ 2`, `1 ≤ N ≤ M`
(`M = N + k`) and every unit `ψ ∈ ℂ^d`, every single copy of Werner's output (57) has fidelity
`⟨ψ|ρ_i|ψ⟩ = (N(M+d) + M − N)/(M(N+d))`. -/
theorem eq_59 (d N k : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N) (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ)
    (i : Fin (N + k)) :
    expect (siteReduce i (wernerOut d N k ψ)) ψ =
      ((((N : ℝ) * (((N + k : ℕ) : ℝ) + d) + k) / (((N + k : ℕ) : ℝ) * ((N : ℝ) + d)) : ℝ) : ℂ) := by sorry

end QCloneFan
