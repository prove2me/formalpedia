-- Prove2me | Theorems.hex_d0.hex_9f.Thm_RealQT_proposition_A_10
-- name    : RealQT.proposition_A_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:01.703074+00:00
-- url     : https://prove2.me/theorems/d09f5fda-dd55-5596-a0bf-859ac66a88ac
-- title:
--   Proposition A.10 — $\bar\Gamma^{(j+k)}\{A\otimes_KB\}=\bar\Gamma^{(j)}\{A\}\otimes_R\bar\Gamma^{(k)}\{B\}$
-- statement:
--   For all $j,k\ge1$ and all complex $A\in\mathbb C^{d_A\times d_A}$, $B\in\mathbb C^{d_B\times d_B}$,
--
--   $$
--   \bar\Gamma^{(j+k)}\{A\otimes_KB\}=\bar\Gamma^{(j)}\{A\}\otimes_R\bar\Gamma^{(k)}\{B\}.
--   $$
--
--   The R-product is the image of the complex Kronecker product: it is the composition rule that $\bar\Gamma^{(n)}$ turns $\otimes_K$ into.
--
--   Differences from the source:
--   - encoding: $\cong$ (phase factors moved to the left) → equality in the phase-left layout, rows indexed by $\{0,1\}^n\times\iota$; reason: the source's identification made explicit
--   - encoding: $j,k$ unrestricted, $A\in\bigotimes_i\mathbb C^{d_{A_i}\times d_{A_i}}$ → $j,k\ge1$, $A$ on any finite index set of size $d_A=\prod_id_{A_i}$; reason: the $0$-fold representation is undefined; the statement depends on $A$ only through its matrix
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 30 (PDF p. 30), Proposition A.10, eq. (32)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_60.hex_39.Def_RealQT_rprod

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition A.10** (eq. (32), p. 30). The R-product is the image of the complex Kronecker
product: for all `j, k ≥ 1` and complex `A ∈ ℂ^{d_A×d_A}`, `B ∈ ℂ^{d_B×d_B}`,
`Γ̄⁽ʲ⁺ᵏ⁾{A ⊗_K B} = Γ̄⁽ʲ⁾{A} ⊗_R Γ̄⁽ᵏ⁾{B}` (phase-left layout). -/
theorem proposition_A_10 (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
    nGamma (j + k) (A ⊗ₖ B) = rprod (nGamma j A) (nGamma k B) := by sorry

end RealQT
