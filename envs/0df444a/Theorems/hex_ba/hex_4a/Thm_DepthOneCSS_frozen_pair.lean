-- Prove2me | Theorems.hex_ba.hex_4a.Thm_DepthOneCSS_frozen_pair
-- name    : DepthOneCSS.frozen_pair
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:17.187205+00:00
-- url     : https://prove2.me/theorems/ba4a14bc-1ccc-5709-89de-efb973c18662
-- title:
--   Frozen-cube pair layer — $S_aCS^\dagger_{ab}$ on the four pairs multiplies codeword $(\lambda_1,\lambda_2)$ by $i^{\lambda_1+\lambda_2-\lambda_1\lambda_2}$
-- statement:
--   On the frozen cube $[[8,2,2]]$ (Eq. (7)), the depth-one layer applying $S$ to the first member $a$ and $CS^\dagger$ across each pair $\{a,b\}\in\{\{1,2\},\{3,4\},\{5,6\},\{7,8\}\}$ multiplies the basis state $|s\rangle$ by $i^{\sum(s_a-s_as_b)}$, preserves the code, and multiplies the codeword with logical bits $(\lambda_1,\lambda_2)$ (logical basis $\bar X_1=X_1X_2X_5X_8$, $\bar X_2=X_1X_3X_4X_8$) by $i^{\lambda_1+\lambda_2-\lambda_1\lambda_2}$, i.e. it acts as $\bar S_1\bar S_2$ times a controlled-$\bar S^\dagger$.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: the codeword with logical bits (λ₁, λ₂) → logicalState frozenCube frozenXbar λ (coset of λ₁X̄₁ + λ₂X̄₂ + S_X); reason: the logical basis fixed on p. 4
-- source:
--   arXiv:2610.06730v1, Frozen-cube pair layer (Section III, PDF 5), p. 5

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Frozen-cube pair layer (Sec. III, p. 5). The depth-one layer applying `S` to the first member
`a` of each pair `{a, b}` (`{1,2}, {3,4}, {5,6}, {7,8}`) and `CS†` across the pair multiplies a
basis state by `i^{∑ (s_a − s_a s_b)}`, preserves the frozen cube and multiplies the codeword with
logical bits `(λ₁, λ₂)` (basis of p. 4) by `i^{λ₁ + λ₂ − λ₁λ₂}`, i.e. acts as `S̄₁ S̄₂` times a
controlled-`S̄†`. -/
theorem frozen_pair :
    frozenPairLayer = Matrix.diagonal (fun s => I ^ pairExponent s) ∧
    PreservesCode frozenCube frozenPairLayer ∧
    ∀ lam : BVec (Fin 2),
      frozenPairLayer *ᵥ logicalState frozenCube frozenXbar lam =
        (I ^ (((lam 0).val : ℤ) + (lam 1).val - (lam 0).val * (lam 1).val)) •
          logicalState frozenCube frozenXbar lam := by sorry

end DepthOneCSS
