-- Prove2me | Theorems.hex_77.hex_24.Thm_CatalyticLorenzRE_eq_D59
-- name    : CatalyticLorenzRE.eq_D59
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:43.611709+00:00
-- url     : https://prove2.me/theorems/772476da-28e6-5ca1-960e-68e7fb9c93e7
-- title:
--   Eqs. (D.57)-(D.59) — Q₂ values of the qubit pair C_ε, multiplicativity of Q₂ under ⊙, 2∫Δ_ε = cε⁴ with c > 1/150
-- statement:
--   **Eqs. (D.57)-(D.59).** For $C_\epsilon$ of (D.54), every $0<\epsilon<\sqrt3/2$, and $Q_2[h]=2\int_0^\infty h$: $Q_2[h_{C_\epsilon}]=1+\epsilon^2\ln3$; $Q_2[h_{C_\epsilon\otimes C_\epsilon}]=1+2\epsilon^2\ln3+(2/3+(\ln3)/2)\epsilon^4$; $2\int_0^\infty\Delta_\epsilon=c\,\epsilon^4$ with $c=2/3+(\ln3)/2-(\ln3)^2$; and $h_{C_\epsilon\otimes C_\epsilon}(\gamma)\ne(h_{C_\epsilon}\odot h_{C_\epsilon})(\gamma)$ for some $\gamma\ge0$. Moreover $Q_2[h\odot k]=Q_2[h]Q_2[k]$ for all admissible $h,k$, and $c>1/150$.
--
--   Differences from the source:
--   - encoding: h ⊙ k for arbitrary admissible curves "by uniform classical approximation" (Definition 17) → `cprod h k γ` = the common limit of (h_{X_n} ⊙ h_{Y_n})(γ) over all approximating sequences in fixed sectors (`ProdLimit`), 0 if none; reason: the paper's definition; existence and independence of the limit are the conjuncts of `classical_product_props`, not built into the definition
--   - encoding: (D.57) obtained through the resolvent formula (D.56) of [22] → the values stated for Q₂ = 2∫ h of the hockey-stick curves directly; reason: the planned content is the value of Q₂ (the quoted formula (D.56) is excluded); numerically checked at ε = 0.1, 0.5
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Eqs. (D.57)-(D.59), p. 27

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Eqs. (D.57)-(D.59)** (arXiv:2607.01712v4, Eqs. (D.57)-(D.59), p. 27). For the qubit pair `C_ε`
of (D.54), `0 < ε < √3/2`, and `Q₂[h] = 2∫₀^∞ h`: `Q₂[h_{C_ε}] = 1 + ε² ln 3`,
`Q₂[h_{C_ε⊗C_ε}] = 1 + 2ε² ln 3 + (2/3 + (ln 3)/2)ε⁴`; `Q₂[h ⊙ k] = Q₂[h] Q₂[k]` for all admissible
`h, k`; `2∫₀^∞ Δ_ε = cε⁴` with `c = 2/3 + (ln 3)/2 - (ln 3)² > 1/150`; hence
`h_{C_ε⊗C_ε} ≠ h_{C_ε} ⊙ h_{C_ε}`. -/
theorem eq_D59 :
    (∀ ε : ℝ, 0 < ε → ε < Real.sqrt 3 / 2 →
      Q2 (Ceps ε).hockey = 1 + Real.log 3 * ε ^ 2 ∧
      Q2 ((Ceps ε).tensor (Ceps ε)).hockey =
        1 + 2 * Real.log 3 * ε ^ 2 + (2 / 3 + Real.log 3 / 2) * ε ^ 4 ∧
      2 * ∫ γ in Set.Ioi (0 : ℝ), prodDiff (Ceps ε) (Ceps ε) γ =
        (2 / 3 + Real.log 3 / 2 - Real.log 3 ^ 2) * ε ^ 4 ∧
      ∃ γ : ℝ, 0 ≤ γ ∧
        ((Ceps ε).tensor (Ceps ε)).hockey γ ≠ cprod (Ceps ε).hockey (Ceps ε).hockey γ) ∧
    (∀ h k : ℝ → ℝ, IsAdmissible h → IsAdmissible k → Q2 (cprod h k) = Q2 h * Q2 k) ∧
    (1 : ℝ) / 150 < 2 / 3 + Real.log 3 / 2 - Real.log 3 ^ 2 := by sorry

end CatalyticLorenzRE
