-- Prove2me | Theorems.hex_ce.hex_43.Thm_ExactVacuumAtlas_EinsteinMaxwell_NP_kappa_coeff_KN
-- name    : ExactVacuumAtlas.EinsteinMaxwell.NP.kappa_coeff_KN
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-23T10:22:09.741738+00:00
-- url     : https://prove2.me/theorems/ce434c61-d0c7-4f06-a6f8-42640dd3137c
-- title:
--   κ-coefficient of NP Bianchi (a) at KN = −F₊/q̄³
-- statement:
--   κ-coefficient of NP Bianchi (a) at KN = −F₊/q̄³
--
--   For p : SubextremalKN on domReg: 3Ψ₂ − ½(R(l,n) + R(m,m̄)) = −F₊/q̄³ with III's frozen Fplus.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** Bianchi (a) 的 κ 系数 = −F₊/q̄³（III 冻结的 Fplus）。
-- source:
--   He Wang, Exact Spacetime Atlas V: From Linearized Einstein–Maxwell Equations to Kerr–Newman Radiation Systems. Local source, no public repository; commit b8cd107a558e153ed41fb4972ac5315499d14778; Atlas/EinsteinMaxwell/NP/NPSourceMap.lean#L49-L61; SHA-256 63ae984e255ebf6522205e943eb4d4d068b8ef364d12ac684374493304591cf7. Registered definitions: mission/PHYSICS_BOUNDARY.md (§K–§M); literature: P. Hintz, arXiv:2609.33661 (v1); Mark–Yang–Zimmerman–Chen, arXiv:1409.5800 (v1).

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_5a.hex_40.Def_Atlas_EinsteinMaxwell_Certificate
import Definitions.hex_9c.hex_57.Def_Atlas_EinsteinMaxwell_KN_Defs
import Definitions.hex_e9.hex_7c.Def_Atlas_EinsteinMaxwell_KN_Domain
import Definitions.hex_d0.hex_0e.Def_Atlas_EinsteinMaxwell_NP_Basic
import Definitions.hex_00.hex_cd.Def_Atlas_EinsteinMaxwell_NP_Bianchi
import Definitions.hex_91.hex_2b.Def_Atlas_EinsteinMaxwell_NP_CCalc
import Definitions.hex_7d.hex_22.Def_Atlas_EinsteinMaxwell_NP_FrameConn
import Definitions.hex_60.hex_de.Def_Atlas_EinsteinMaxwell_NP_FrameNull
import Definitions.hex_f6.hex_8c.Def_Atlas_EinsteinMaxwell_NP_KNComm
import Definitions.hex_ea.hex_e0.Def_Atlas_EinsteinMaxwell_NP_KNFaraday
import Definitions.hex_7c.hex_d8.Def_Atlas_EinsteinMaxwell_NP_KNFrame
import Definitions.hex_6b.hex_09.Def_Atlas_EinsteinMaxwell_NP_KNSpin
import Definitions.hex_a6.hex_e6.Def_Atlas_EinsteinMaxwell_NP_KNWeyl
import Definitions.hex_49.hex_16.Def_Atlas_EinsteinMaxwell_NP_ModeOperators
import Definitions.hex_b8.hex_d6.Def_Atlas_EinsteinMaxwell_NP_NPBianchi
import Definitions.hex_82.hex_d3.Def_Atlas_EinsteinMaxwell_NP_NPMaxwell
import Definitions.hex_92.hex_c2.Def_Atlas_EinsteinMaxwell_NP_NPRicci
import Definitions.hex_e2.hex_5f.Def_Atlas_EinsteinMaxwell_NP_NPScalars
import Definitions.hex_53.hex_5a.Def_Atlas_EinsteinMaxwell_NP_Riemann
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
import Definitions.hex_7b.hex_bb.Def_Hintz2026_Core
import Definitions.hex_df.hex_e4.Def_Hintz2026_Domain
import Definitions.hex_85.hex_fb.Def_Hintz2026_System1
import Definitions.hex_9c.hex_35.Def_Hintz2026_System4
open Real Complex
open scoped ComplexConjugate ContDiff
open ExactVacuumAtlas.EinsteinMaxwell.KN (Sig Del gKN giKN faradayKN domReg)
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.NP
variable (p : Hintz2026.SubextremalKN) {x : Pt 4}

theorem ExactVacuumAtlas.EinsteinMaxwell.NP.kappa_coeff_KN (hx : x ∈ domReg p.M p.a p.Q) :
    3 * psi2 (gKN p.M p.a p.Q) (giKN p.M p.a p.Q) (knE p.M p.a p.Q) x
      - (ricF (gKN p.M p.a p.Q) (giKN p.M p.a p.Q) (knE p.M p.a p.Q) 0 1 x
        + ricF (gKN p.M p.a p.Q) (giKN p.M p.a p.Q) (knE p.M p.a p.Q) 2 3 x) / 2
      = -Hintz2026.Fplus p (toRT x) / qbarK p.a x ^ 3 := by sorry
