-- Prove2me | Theorems.hex_6a.hex_11.Thm_GL2QFT_Circuits_quadraticPowerCircuit_correct
-- name    : GL2QFT.Circuits.quadraticPowerCircuit_correct
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T13:46:06.877145+00:00
-- url     : https://prove2.me/theorems/6a11381f-af52-5b15-87a1-929077c950a1
-- title:
--   Exact clean quadratic power circuits and polynomial gate bounds
-- statement:
--   Let $D$ describe a quadratic field extension of $\mathbb F_q$, let $r$ be the degree of the base field over its prime field, and set $w=\lceil\log_2(q^2)\rceil$. For every adequate loop budget, the explicit Clifford+T circuits implement the coordinate maps
--   $$ (z,s,t)\longmapsto ((z,s,t),h^sz^t),\qquad (z,e)\longmapsto (z-h^e,e) $$
--   exactly on their packed coefficient registers, with every ancillary register returned to zero. Each circuit has at most
--   $$4\,000\,000\,(w+1)r^2(w+2)^2$$
--   gates. The statement covers every supplied field model, including characteristic two and $q=2$. This supplies the arithmetic, layout, cleanup and size part of the uniform quadratic-extension implementation.
-- source:
--   Concrete implementation of GL2QFT.Circuits.quadraticPowerProgram_uniform in the Quantum Fourier transform toolbox mission.

import Definitions.hex_4d.hex_1e.Def_GL2QFT_Circuits_QuadraticPowerCircuit
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.QuadraticPowerProgram QuadraticCircuitRL QuadraticCircuitBoundsRL

theorem GL2QFT.Circuits.quadraticPowerCircuit_correct (D : FieldData) (N : ℕ) (hN : Ready D N) :
    ((pmCircuit D N).length ≤ 4000000*weight D ∧
      ∀ x : PMInput D,act (circUnitary (pmCircuit D N)) (ket (padTo (pmW D) (pmInCode D x)))=
        ket (padTo (pmW D) (pmOutCode D (pm D x)))) ∧
    ((esCircuit D N).length ≤ 4000000*weight D ∧
      ∀ x : ESInput D,act (circUnitary (esCircuit D N)) (ket (padTo (esW D) (esCode D x)))=
        ket (padTo (esW D) (esCode D (es D x)))) := by sorry
