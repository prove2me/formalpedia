-- Prove2me | Theorems.hex_a8.hex_a7.Thm_ExactVacuumAtlas_EinsteinMaxwell_NP_NullFrameData_weylF_trace
-- name    : ExactVacuumAtlas.EinsteinMaxwell.NP.NullFrameData.weylF_trace
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-23T10:19:25.302821+00:00
-- url     : https://prove2.me/theorems/a8a76eb9-c749-419a-ab46-85e7aadb390e
-- title:
--   Frame trace-freeness of Weyl
-- statement:
--   Frame trace-freeness of Weyl
--
--   For a null frame: Σ_{KL} η^{KL} C_{KJLB} = 0 (η⁻¹ = η).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** Weyl 标架迹为零。
-- source:
--   He Wang, Exact Spacetime Atlas V: From Linearized Einstein–Maxwell Equations to Kerr–Newman Radiation Systems. Local source, no public repository; commit b8cd107a558e153ed41fb4972ac5315499d14778; Atlas/EinsteinMaxwell/NP/FrameNull.lean#L393-L419; SHA-256 89b93964d08a58f81f17ec29d939043c67b8a5c7a9a375bb5c15b99bf70dff0a. Registered definitions: mission/PHYSICS_BOUNDARY.md (§K–§M); literature: P. Hintz, arXiv:2609.33661 (v1); Mark–Yang–Zimmerman–Chen, arXiv:1409.5800 (v1).

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_5a.hex_40.Def_Atlas_EinsteinMaxwell_Certificate
import Definitions.hex_9c.hex_57.Def_Atlas_EinsteinMaxwell_KN_Defs
import Definitions.hex_e9.hex_7c.Def_Atlas_EinsteinMaxwell_KN_Domain
import Definitions.hex_d0.hex_0e.Def_Atlas_EinsteinMaxwell_NP_Basic
import Definitions.hex_91.hex_2b.Def_Atlas_EinsteinMaxwell_NP_CCalc
import Definitions.hex_7d.hex_22.Def_Atlas_EinsteinMaxwell_NP_FrameConn
import Definitions.hex_60.hex_de.Def_Atlas_EinsteinMaxwell_NP_FrameNull
import Definitions.hex_7c.hex_d8.Def_Atlas_EinsteinMaxwell_NP_KNFrame
import Definitions.hex_53.hex_5a.Def_Atlas_EinsteinMaxwell_NP_Riemann
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
open scoped ContDiff Matrix
open Complex
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.NP
open ExactVacuumAtlas.EinsteinMaxwell.NP.NullFrameData
variable {g gi : Metric 4} {E Θ : Fin 4 → Fin 4 → Pt 4 → ℂ} {U : Set (Pt 4)}

theorem ExactVacuumAtlas.EinsteinMaxwell.NP.NullFrameData.weylF_trace (hN : NullFrameData g gi E Θ U) {x : Pt 4} (hx : x ∈ U) (J B : Fin 4) :
    ∑ K, ∑ L, etaNull K L * weylF g gi E K J L B x = 0 := by sorry
