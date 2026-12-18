-- Prove2me | Theorems.hex_4f.hex_37.Thm_MixedTomoReduction_lemma_5_5
-- name    : MixedTomoReduction.lemma_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:22.556478+00:00
-- url     : https://prove2.me/theorems/4f3738be-6b6a-5878-af2f-46b93581e9a7
-- title:
--   The first moment operator $M^{(1)}_{\mathrm{mom}}=\frac1nX_{n+1}(\Pi^n_{\mathrm{sym}}\otimes I)$
-- statement:
--   Let $n\ge1$ and $d\ge2$. Then
--   $$M^{(1)}_{\mathrm{mom}}=\frac1n\cdot X_{n+1}\cdot\big(\Pi^n_{\mathrm{sym}}\otimes I\big).$$
--
--   With Proposition 5.3 it gives the unbiasedness of the GPS estimator (Lemma 5.7).
--
--   Differences from the source: none.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 32, Lemma 5.5

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 5.5 (p. 32): `M^{(1)}_mom = (1/n) X_{n+1} (Π^n_sym ⊗ I)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_5_5 (d n : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) :
    momentOp (a := Fin d) n 1 =
      ((n : ℂ)⁻¹) • (permAction (jm (n + 1) (Fin.last n)) *
        tensorAppend (symProjector (Fin d) n) (1 : Op (Word (Fin d) 1))) := by sorry

end MixedTomoReduction
