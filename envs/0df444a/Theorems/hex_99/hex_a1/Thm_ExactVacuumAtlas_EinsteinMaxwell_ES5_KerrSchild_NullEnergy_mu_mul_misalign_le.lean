-- Prove2me | Theorems.hex_99.hex_a1.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_KerrSchild_NullEnergy_mu_mul_misalign_le
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.NullEnergy.mu_mul_misalign_le
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-04T18:00:06.907775+00:00
-- url     : https://prove2.me/theorems/99a1e0d8-9688-4077-8e32-b49a3c310d04
-- title:
--   Each coefficient dominates mu, so nullSOS - mu·misalign is a nonnegative sum
-- statement:
--   Each coefficient dominates `mu`, so `nullSOS - mu·misalign` is a nonnegative sum.
--
--   **Scope.** Supporting result in the formal proof chain of Atlas VII Unit A: the restricted geodesic Kerr–Schild obstruction on the actual asymptotic branch of the five-dimensional, $\Lambda = 0$, source-free Einstein–Maxwell radial system with two equal-magnitude angular momenta. It asserts exactly the Lean statement of this node for the data stated there; it does not claim the existence of a solution, a horizon or a black hole.
-- source:
--   He Wang, Exact Spacetime Atlas VII, Unit A (restricted Kerr–Schild obstruction on the actual asymptotic branch, VII17). Local source, no public repository; commit f64ba9c823ec; Atlas/EinsteinMaxwell/ES5/KerrSchild/NullRicciEnergy.lean#L89-L106; SHA-256 70e4af6f35074a925369db1c80c437687dda58ca8dd01131091fded7e18d928f. Registered definitions: mission/PHYSICS_BOUNDARY.md (Atlas VII sections P–XVII). Physical Kerr–Schild obstruction: Fröb–Khavkine–Málek–Pravda, Eur. Phys. J. C 82 (2022) 215, arXiv:2112.13266 (Eqs. 23–25, 33, 59–60).

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
import Definitions.hex_bc.hex_e9.Def_Atlas_EinsteinMaxwell_ES5_Generic_Cert
import Definitions.hex_f9.hex_33.Def_Atlas_EinsteinMaxwell_ES5_Generic_Data
import Definitions.hex_80.hex_79.Def_Atlas_EinsteinMaxwell_ES5_Generic_Reduced
import Definitions.hex_ef.hex_af.Def_Atlas_EinsteinMaxwell_ES5_Generic_Tables
import Definitions.hex_ec.hex_b6.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_ChargedTail
import Definitions.hex_61.hex_4b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_CompactifiedBridge
import Definitions.hex_a9.hex_c8.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_CompactifiedResiduals
import Definitions.hex_cb.hex_6e.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_MaxwellFrame
import Definitions.hex_0d.hex_bc.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_NullRicciEnergy
import Definitions.hex_61.hex_f0.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PaperGauge
import Definitions.hex_cf.hex_5b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PolynomialJet
import Definitions.hex_38.hex_e2.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_RadialBVP
import Definitions.hex_cb.hex_5d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_RadialBVPEquivalence
import Definitions.hex_84.hex_eb.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_RicciNullDirections
import Definitions.hex_30.hex_4d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_ScalarCertificate
import Definitions.hex_e1.hex_0d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_SmoothBranch
open scoped Matrix
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Radial
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.NullDirections
open ExactVacuumAtlas.EinsteinMaxwell.D (einsteinMaxwellD)

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.NullEnergy.mu_mul_misalign_le (f m N w p a : ℝ → ℝ) (x : Pt 5) (k : Fin 5 → ℝ) :
    muCoeff f m N w p a x * misalign f m N w p a x k ≤ nullSOS f m N w p a x k := by sorry
