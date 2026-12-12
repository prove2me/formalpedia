-- Prove2me | Theorems.hex_d6.hex_a6.Thm_HILL_PRG_owf_input_length_normal
-- name    : HILL.PRG.owf_input_length_normal
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:50:05.049608+00:00
-- url     : https://prove2.me/theorems/d6a6cfba-5fa9-59d9-9704-632e7cd11e1c
-- title:
--   One-way functions with input length $n$
-- statement:
--   If a one-way function exists in the model, then there is a one-way function $f:\{0,1\}^n\to\{0,1\}^{\ell_n}$ whose input length equals the security parameter:
--
--   $$
--   \exists F\ \mathrm{OWF}\quad\Longrightarrow\quad \exists F\ \mathrm{OWF}\ \text{with}\ t_n=n\ \text{for all}\ n.
--   $$
--
--   The paper assumes this normalization throughout Section 6 (the one-way function there is $f:\{0,1\}^n\to\{0,1\}^{\ell_n}$), and Theorem 6.2 is stated under it; this lemma supplies the normalization for an arbitrary one-way function ensemble $f:\{0,1\}^{t_n}\to\{0,1\}^{\ell_n}$ with $t_n$ a P-time polynomial parameter.
--
--   **Formalization Note** One-wayness is the model's `IsOWF`: uniform P-time evaluation without advice and negligible inversion probability against every uniform PPT inverter.
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, SIAM J. Comput. 28(4), 1999, p. 1369 Definition 2.9, p. 1372 Definition 3.2, and pp. 1384–1385 (Section 6 setting f : {0,1}^n → {0,1}^{ℓ_n}); https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model

namespace HILL.PRG

/-- A one-way function can be assumed to have input length equal to the security
parameter. -/
theorem owf_input_length_normal :
    (∃ F : FunEns, IsOWF F) → ∃ F : FunEns, IsOWF F ∧ ∀ n, F.t n = n := by sorry

end HILL.PRG
