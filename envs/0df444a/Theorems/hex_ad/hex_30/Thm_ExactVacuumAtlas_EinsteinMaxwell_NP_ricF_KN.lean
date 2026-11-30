-- Prove2me | Theorems.hex_ad.hex_30.Thm_ExactVacuumAtlas_EinsteinMaxwell_NP_ricF_KN
-- name    : ExactVacuumAtlas.EinsteinMaxwell.NP.ricF_KN
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-23T10:22:06.23716+00:00
-- url     : https://prove2.me/theorems/ad30575b-031d-4b65-b8c8-5ffc72dfb77b
-- title:
--   IV's Ricci tensor in the KN frame
-- statement:
--   IV's Ricci tensor in the KN frame
--
--   On domReg, the only potentially nonzero frame-Ricci entries are R(l,n) = R(n,l) = R(m,m̄) = R(m̄,m) = Q²/Σ²; all remaining entries are zero. The formula also covers Q = 0, in which case these four entries vanish as well.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** KN 标架 Ricci：仅 (l,n)、(n,l)、(m,m̄)、(m̄,m) 四个位置可能非零，其值均为 Q²/Σ²，其余为零；Q=0 时这四项也为零。
-- source:
--   He Wang, Exact Spacetime Atlas V: From Linearized Einstein–Maxwell Equations to Kerr–Newman Radiation Systems. Local source, no public repository; commit b8cd107a558e153ed41fb4972ac5315499d14778; Atlas/EinsteinMaxwell/NP/KNWeyl.lean#L162-L173; SHA-256 13cac1a0822e84fed504493d4cce2dee2d08d9f7487c29671f1afdcefef95064. Registered definitions: mission/PHYSICS_BOUNDARY.md (§K–§M); literature: P. Hintz, arXiv:2609.33661 (v1); Mark–Yang–Zimmerman–Chen, arXiv:1409.5800 (v1).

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
import Definitions.hex_f6.hex_8c.Def_Atlas_EinsteinMaxwell_NP_KNComm
import Definitions.hex_ea.hex_e0.Def_Atlas_EinsteinMaxwell_NP_KNFaraday
import Definitions.hex_7c.hex_d8.Def_Atlas_EinsteinMaxwell_NP_KNFrame
import Definitions.hex_6b.hex_09.Def_Atlas_EinsteinMaxwell_NP_KNSpin
import Definitions.hex_a6.hex_e6.Def_Atlas_EinsteinMaxwell_NP_KNWeyl
import Definitions.hex_e2.hex_5f.Def_Atlas_EinsteinMaxwell_NP_NPScalars
import Definitions.hex_53.hex_5a.Def_Atlas_EinsteinMaxwell_NP_Riemann
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
open Real Complex
open scoped ComplexConjugate
open ExactVacuumAtlas.EinsteinMaxwell.KN (Sig Del gKN giKN faradayKN domReg)
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.NP
variable {M a Q : ℝ} {x : Pt 4}
local notation "OM" => omL (gKN M a Q) (giKN M a Q) (knE M a Q) (knTh M a Q)

theorem ExactVacuumAtlas.EinsteinMaxwell.NP.ricF_KN (hx : x ∈ domReg M a Q) (A B : Fin 4) :
    ricF (gKN M a Q) (giKN M a Q) (knE M a Q) A B x
      = (!![0, ((Q ^ 2 / Sig a (x 1) (x 2) ^ 2 : ℝ) : ℂ), 0, 0; ((Q ^ 2 / Sig a (x 1) (x 2) ^ 2 : ℝ) : ℂ), 0, 0, 0;
          0, 0, 0, ((Q ^ 2 / Sig a (x 1) (x 2) ^ 2 : ℝ) : ℂ); 0, 0, ((Q ^ 2 / Sig a (x 1) (x 2) ^ 2 : ℝ) : ℂ), 0] :
          Matrix (Fin 4) (Fin 4) ℂ) A B := by sorry
