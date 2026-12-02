-- Prove2me | Theorems.hex_b8.hex_a9.Thm_GL2QFT_Circuits_quadraticPowerCircuit_printer
-- name    : GL2QFT.Circuits.quadraticPowerCircuit_printer
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T13:45:57.211793+00:00
-- url     : https://prove2.me/theorems/b8a994ed-775d-57bc-81d0-38aa0a4c6591
-- title:
--   Polynomial-time printers for the fixed quadratic power circuits
-- statement:
--   For the fixed power-product and exponent-subtraction circuits of the quadratic-coordinate compiler, there are polynomial-time algorithms that print their unary wire counts and complete Clifford+T instruction lists from the binary field description and unary precision parameter. In symbols, for $i\in\{\mathrm{PM},\mathrm{ES}\}$,
--   $$ B_i(\operatorname{enc}(D)\,1^k)=1^{W_i(D)}\operatorname{enc}(C_i(D,N(D,k))), $$
--   where the common iteration budget $N(D,k)$ is adequate for every arithmetic and copy loop. The circuits and work layouts are fixed by the published definition. The remaining assertion concerns only uniform generation of these circuits; their exact action and gate bounds are asserted separately in the correctness theorem.
-- source:
--   Concrete implementation of GL2QFT.Circuits.quadraticPowerProgram_uniform in the Quantum Fourier transform toolbox mission.

import Definitions.hex_4d.hex_1e.Def_GL2QFT_Circuits_QuadraticPowerCircuit
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.QuadraticPowerProgram QuadraticCircuitRL QuadraticCircuitBoundsRL

theorem GL2QFT.Circuits.quadraticPowerCircuit_printer :
    ∃ (N : FieldData→ℕ→ℕ) (buildPM buildES : Str→Str),
      PolyTimeComputable buildPM ∧ PolyTimeComputable buildES ∧
      ∀ (D : FieldData) (k : ℕ),Ready D (N D k) ∧
        buildPM (D.encData++encNat k)=encNat (pmW D)++encLayer (pmCircuit D (N D k)) ∧
        buildES (D.encData++encNat k)=encNat (esW D)++encLayer (esCircuit D (N D k)) := by sorry
