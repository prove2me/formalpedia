-- Prove2me | Theorems.hex_aa.hex_a5.Thm_ParticleGR_G_eq_christoffel_antisymm
-- name    : ParticleGR.G_eq_christoffel_antisymm
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T17:25:22.670907+00:00
-- url     : https://prove2.me/theorems/aaa508fe-ae64-5fb3-9f96-e89f70b3fa8b
-- title:
--   Step — G is the antisymmetrized Christoffel
-- statement:
--   The note's tensor G_αβγ equals Γ_βαγ - Γ_αβγ (antisymmetrizing the first two Christoffel indices). A provable identity from the Christoffel definition and metric symmetry.
-- source:
--   https://assumptionsofphysics.org/problems/004-ParticleGR ; https://github.com/assumptionsofphysics/assumptionsofphysics/blob/master/Notes/2018-ParticleGR/ParticleGravitation.tex

import Mathlib
import Definitions.hex_e1.hex_f0.Def_ParticleGR_Framework

namespace ParticleGR
theorem G_eq_christoffel_antisymm (M : Metric) (x : ST) (α β γ : Fin 4) :
    Gtensor M x α β γ = christoffelLower M x β α γ - christoffelLower M x α β γ := by sorry
end ParticleGR
