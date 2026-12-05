-- Prove2me | Theorems.hex_4a.hex_89.Thm_WeilConjectures_Etale_tIdeal_le_radical
-- name    : WeilConjectures.Etale.tIdeal_le_radical
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:35.869076+00:00
-- url     : https://prove2.me/theorems/4a891b6e-06a2-5e84-85e3-adc704b87791
-- title:
--   $J\subseteq\sqrt I$ implies $J[t]+(t)\subseteq\sqrt{I[t]+(t)}$
-- statement:
--   For ideals $I,J$ of $C$ with $J\subseteq\sqrt I$, the ideal $J[t]+(t)$ of $C[t]$ is contained in the radical of $I[t]+(t)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.tIdeal_le_radical (C : Type) [CommRing C] (I J : Ideal C) (h : J ≤ I.radical) :
    tIdeal C J ≤ (tIdeal C I).radical := by sorry
