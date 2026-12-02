-- Prove2me | Theorems.hex_b9.hex_2e.Thm_OrthogonalPairLaw_parity_bias_and_total_variation
-- name    : OrthogonalPairLaw.parity_bias_and_total_variation
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T14:47:51.579073+00:00
-- url     : https://prove2.me/theorems/b92e8062-5d97-5956-8992-c4c772aae864
-- title:
--   The uniform law on orthogonal binary pairs: exact parity bias and total variation
-- statement:
--   Let $m\ge0$, $Q=2^m$, and let $P$ be uniform on the pairs $(a,b)\in(\mathbb F_2^m)^2$ with $a\cdot b=0$. Its mass is $2/[Q(Q+1)]$ on that set and zero elsewhere. Write $U$ for the uniform law on all pairs. For every $(u,v)\ne(0,0)$ one has
--
--   $$\big|\mathbb E_P(-1)^{u\cdot a+v\cdot b}\big|=\frac1{Q+1},\qquad d_{\mathrm{TV}}(P,U)=\frac{Q-1}{2Q}.$$
--
--   Here total variation is half the sum of absolute point-mass differences. A parity depending on only one half is included. Individual parity biases thus vanish with dimension although statistical distance tends to one half.
-- source:
--   Self-contained orthogonal-pairs calculation, P05-C02, exact Fourier coefficient and half-L1 formulas; classical bilinear bent-function example.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators

theorem OrthogonalPairLaw.parity_bias_and_total_variation (m : ℕ) :
    let X := Fin m → Bool × Bool
    let F := fun x : X => ∏ i, (if (x i).1 && (x i).2 then (-1 : ℚ) else 1)
    let χ := fun u x : X => ∏ i,
      (if ((u i).1 && (x i).1) ^^ ((u i).2 && (x i).2) then (-1 : ℚ) else 1)
    let Q := (2 : ℚ)^m
    let P := fun x : X => if F x = 1 then 2 / (Q * (Q + 1)) else 0
    (∑ x : X, P x) = 1 ∧
    (∀ u : X, u ≠ (fun _ => (false,false)) →
      |∑ x : X, P x * χ u x| = 1 / (Q + 1)) ∧
    (∑ x : X, |P x - 1 / Q^2|) / 2 = (Q - 1) / (2 * Q) := by sorry
