-- Prove2me | Theorems.hex_a7.hex_a8.Thm_MixedTomoReduction_lemma_5_6
-- name    : MixedTomoReduction.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:22.616346+00:00
-- url     : https://prove2.me/theorems/a7a89c5d-3e44-5532-9448-279510e5b1c5
-- title:
--   The second moment operator
-- statement:
--   Let $n\ge1$ and $d\ge2$. Then
--   $$M^{(2)}_{\mathrm{mom}}=\frac1{n^2}\big(X_{n+2}X_{n+1}+(n+1,n+2)\big)\big(\Pi^n_{\mathrm{sym}}\otimes I^{\otimes2}\big)-\mathrm{Lower}_{\mathrm{mom}},\qquad\mathrm{Lower}_{\mathrm{mom}}=\frac{d+n}{n^2}\cdot d[n]\cdot\int|u\rangle\langle u|^{\otimes(n+2)}du .$$
--
--   With Proposition 5.3 it gives the second moment of the GPS estimator (Lemma 5.8); the term $\mathrm{Lower}_{\mathrm{mom}}$ produces the $\mathrm{SoS}$ remainder.
--
--   Differences from the source: none.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 32, Lemma 5.6

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 5.6 (p. 32): `M^{(2)}_mom = (1/n²)(X_{n+2}X_{n+1} + (n+1, n+2))(Π^n_sym ⊗ I^{⊗2}) − Lower_mom`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_5_6 (d n : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) :
    momentOp (a := Fin d) n 2 =
      (((n : ℂ) ^ 2)⁻¹) • (permAction (jm (n + 2) (Fin.last (n + 1)) * jm (n + 2) ⟨n, by omega⟩ +
          transp ⟨n, by omega⟩ (Fin.last (n + 1))) *
        tensorAppend (symProjector (Fin d) n) (1 : Op (Word (Fin d) 2))) -
      lowerMom n := by sorry

end MixedTomoReduction
