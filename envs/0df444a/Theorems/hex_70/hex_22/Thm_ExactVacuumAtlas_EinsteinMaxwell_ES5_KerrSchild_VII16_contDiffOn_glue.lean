-- Prove2me | Theorems.hex_70.hex_22.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_KerrSchild_VII16_contDiffOn_glue
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VII16.contDiffOn_glue
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-04T18:04:03.965039+00:00
-- url     : https://prove2.me/theorems/70228488-2b16-4298-8aa8-253648e3b3d7
-- title:
--   The glued germ is Cⁿ on (-ε, ε) provided the germ is Cⁿ on (0, ε) and the first n
--   iterated derivatives have finite right limits
-- statement:
--   The glued germ is `Cⁿ` on `(-ε, ε)` provided the germ is `Cⁿ` on `(0, ε)` and the first `n`
--   iterated derivatives have finite right limits.
--
--   **Scope.** Supporting result in the formal proof chain of Atlas VII Unit A: the restricted geodesic Kerr–Schild obstruction on the actual asymptotic branch of the five-dimensional, $\Lambda = 0$, source-free Einstein–Maxwell radial system with two equal-magnitude angular momenta. It asserts exactly the Lean statement of this node for the data stated there; it does not claim the existence of a solution, a horizon or a black hole.
-- source:
--   He Wang, Exact Spacetime Atlas VII, Unit A (restricted Kerr–Schild obstruction on the actual asymptotic branch, VII17). Local source, no public repository; commit f64ba9c823ec; Atlas/EinsteinMaxwell/ES5/KerrSchild/VII16AsymptoticBridge.lean#L353-L370; SHA-256 4eaa449e244a96eb98e0a117308c07eff0f4f640fba2fcee9d527fee281fb022. Registered definitions: mission/PHYSICS_BOUNDARY.md (Atlas VII sections P–XVII). Physical Kerr–Schild obstruction: Fröb–Khavkine–Málek–Pravda, Eur. Phys. J. C 82 (2022) 215, arXiv:2112.13266 (Eqs. 23–25, 33, 59–60).

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
import Definitions.hex_bc.hex_e9.Def_Atlas_EinsteinMaxwell_ES5_Generic_Cert
import Definitions.hex_f9.hex_33.Def_Atlas_EinsteinMaxwell_ES5_Generic_Data
import Definitions.hex_80.hex_79.Def_Atlas_EinsteinMaxwell_ES5_Generic_Reduced
import Definitions.hex_ef.hex_af.Def_Atlas_EinsteinMaxwell_ES5_Generic_Tables
import Definitions.hex_61.hex_4b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_CompactifiedBridge
import Definitions.hex_a9.hex_c8.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_CompactifiedResiduals
import Definitions.hex_48.hex_44.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_FiniteJetObstruction
import Definitions.hex_5d.hex_4a.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_FiniteTaylorJet
import Definitions.hex_4e.hex_7b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_JetRecursion
import Definitions.hex_7f.hex_e5.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_OneSidedExtraction
import Definitions.hex_61.hex_f0.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PaperGauge
import Definitions.hex_cf.hex_5b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PolynomialJet
import Definitions.hex_38.hex_e2.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_RadialBVP
import Definitions.hex_cb.hex_5d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_RadialBVPEquivalence
import Definitions.hex_30.hex_4d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_ScalarCertificate
import Definitions.hex_e1.hex_0d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_SmoothBranch
import Definitions.hex_fd.hex_95.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VII13FiniteBranchSpec
import Definitions.hex_aa.hex_01.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VII16AsymptoticBridge
open Filter Set
open scoped Topology ContDiff
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Compact (pull pullM)
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VII13FiniteBranchSpec (FiniteBranch6)
-- (open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.SmoothExt.Controls: no listed name exists here)
-- (open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Radial: no listed name exists here)

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VII16.contDiffOn_glue (n : ℕ) {L : ℕ → ℝ} {g : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : ContDiffOn ℝ n g (Ioo (0:ℝ) ε))
    (hlim : ∀ k ≤ n, Tendsto (iteratedDeriv k g) (𝓝[>] (0:ℝ)) (𝓝 (L k))) :
    ContDiffOn ℝ n (glue L n g) (Ioo (-ε) ε) := by sorry
