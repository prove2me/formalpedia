-- Prove2me | Theorems.hex_60.hex_ec.Thm_Grunbaum2003_ray_oracle_face_lattice_reconstruction
-- name    : Grunbaum2003.ray_oracle_face_lattice_reconstruction
-- status  : Proved
-- author  : @mikedeng1
-- created : 2026-09-21T05:36:42.119331+00:00
-- url     : https://prove2.me/theorems/60ec78e9-77c6-458e-8d47-5b17e861648a
-- title:
--   Gritzmann–Klee–Westwater theorem — ray-oracle face-lattice reconstruction
-- statement:
--   For each positive dimension, one exact real ray-oracle program reconstructs the complete face lattice of every d-polytope containing the origin in its interior using at most f₀(P) + (d − 1) f_{d−1}(P)² + (5d − 4) f_{d−1}(P) ray queries.
-- source:
--   Branko Grünbaum, Convex Polytopes, 2nd ed. (Springer, 2003), §3.6, unnumbered Gritzmann–Klee–Westwater theorem, printed pp. 52b–52c / PDF pp. 74–75; source.pdf SHA-256 070befaa8c47f043ef9da1df0705910480eb692f044d1843c9f048f3e61fecac.

import Definitions.hex_01.hex_37.Def_Grunbaum2003_IsDPolytope
import Definitions.hex_10.hex_c2.Def_Grunbaum2003_faceCount
import Definitions.hex_99.hex_b1.Def_Grunbaum2003_IsPolytopeRayOracle
import Definitions.hex_bb.hex_26.Def_Grunbaum2003_RayInstruction
import Definitions.hex_fe.hex_bb.Def_Grunbaum2003_RayConfiguration
import Definitions.hex_35.hex_30.Def_Grunbaum2003_rayMachineStep
import Definitions.hex_e6.hex_21.Def_Grunbaum2003_rayMachineRun
import Definitions.hex_00.hex_20.Def_Grunbaum2003_PolytopeFace
import Definitions.hex_0d.hex_ed.Def_Grunbaum2003_IsRayFaceLatticeOutput

set_option autoImplicit false
open scoped BigOperators

namespace Grunbaum2003

theorem ray_oracle_face_lattice_reconstruction (d : ℕ) (hd : 0 < d) :
    ∃ program : List RayInstruction,
      ∀ P : Set (Fin d → ℝ), IsDPolytope P → (0 : Fin d → ℝ) ∈ interior P →
        ∀ oracle : (Fin d → ℝ) → (Fin d → ℝ), IsPolytopeRayOracle P oracle →
          ∃ (t : ℕ) (c : RayConfiguration),
            rayMachineRun program oracle t
              { pc := 0, head := 0, tape := fun _ => 0, queries := 0 } = some c ∧
            program[c.pc]? = some .halt ∧
            c.queries ≤ faceCount P 0 + (d - 1) * (faceCount P (d - 1)) ^ 2 +
              (5 * d - 4) * faceCount P (d - 1) ∧
            IsRayFaceLatticeOutput P c := by sorry

end Grunbaum2003
