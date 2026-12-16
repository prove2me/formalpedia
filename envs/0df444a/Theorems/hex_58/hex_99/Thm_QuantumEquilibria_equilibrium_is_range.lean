-- Prove2me | Theorems.hex_58.hex_99.Thm_QuantumEquilibria_equilibrium_is_range
-- name    : QuantumEquilibria.equilibrium_is_range
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T18:02:32.519279+00:00
-- url     : https://prove2.me/theorems/58998585-cae6-5e0a-8bab-4310aff2fdac
-- title:
--   Step — equilibria are exactly the range
-- statement:
--   The equilibria of an orthogonal projection are exactly its range: Pv=v iff v is in the image of P. Characterizes the fixed points (eigenvalue-1 eigenvectors) as the range. A provable step (idempotence).
-- source:
--   https://assumptionsofphysics.org/problems/009-QuantumStatesAsEquilibria

import Mathlib
import Definitions.hex_ca.hex_89.Def_QuantumEquilibria_Defs

namespace QuantumEquilibria
theorem equilibrium_is_range {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : H →L[ℝ] H) (hP : IsStarProjection P) (v : H) :
    Equilibrium P v ↔ ∃ w, P w = v := by sorry
end QuantumEquilibria
