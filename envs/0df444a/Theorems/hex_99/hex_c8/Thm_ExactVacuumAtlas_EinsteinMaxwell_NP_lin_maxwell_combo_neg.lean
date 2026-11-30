-- Prove2me | Theorems.hex_99.hex_c8.Thm_ExactVacuumAtlas_EinsteinMaxwell_NP_lin_maxwell_combo_neg
-- name    : ExactVacuumAtlas.EinsteinMaxwell.NP.lin_maxwell_combo_neg
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-23T10:24:39.289152+00:00
-- url     : https://prove2.me/theorems/99c8cd8a-ff51-4e21-80ff-4d3bd57ad3bd
-- title:
--   Linearised negative Maxwell combination at KN
-- statement:
--   Linearised negative Maxwell combination at KN
--
--   Negative-branch analogue; sources kept in srcS4, srcS3 (source of res1dN).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** KN 处线性化负支 Maxwell 组合。
-- source:
--   He Wang, Exact Spacetime Atlas V: From Linearized Einstein–Maxwell Equations to Kerr–Newman Radiation Systems. Local source, no public repository; commit b8cd107a558e153ed41fb4972ac5315499d14778; Atlas/EinsteinMaxwell/NP/V03LinMx.lean#L338-L422; SHA-256 70faf22e9e83692c79cdd87754cd04e53ebf59f983c055f9a9013fa7752bb600. Registered definitions: mission/PHYSICS_BOUNDARY.md (§K–§M); literature: P. Hintz, arXiv:2609.33661 (v1); Mark–Yang–Zimmerman–Chen, arXiv:1409.5800 (v1).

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
import Definitions.hex_dd.hex_b3.Def_Atlas_EinsteinMaxwell_NP_V03Family
import Definitions.hex_e9.hex_6b.Def_Atlas_EinsteinMaxwell_NP_V03LinKN
import Definitions.hex_f5.hex_92.Def_Atlas_EinsteinMaxwell_NP_V03LinMx
import Definitions.hex_4f.hex_74.Def_Atlas_EinsteinMaxwell_NP_V03Realize
import Definitions.hex_07.hex_b4.Def_Atlas_EinsteinMaxwell_NP_V03Var
import Definitions.hex_5e.hex_e9.Def_Atlas_EinsteinMaxwell_Variation_Defs
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
import Definitions.hex_7b.hex_bb.Def_Hintz2026_Core
import Definitions.hex_df.hex_e4.Def_Hintz2026_Domain
import Definitions.hex_85.hex_fb.Def_Hintz2026_System1
import Definitions.hex_9c.hex_35.Def_Hintz2026_System4
open Complex Filter Topology
open scoped ComplexConjugate Matrix ContDiff
open ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.Variation
open ExactVacuumAtlas.EinsteinMaxwell.KN (Sig Del gKN giKN domReg domKN faradayKN)
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.NP
variable {M a Q : ℝ} {g gi : ℝ → Metric 4} {F : ℝ → TwoForm 4} {E Θ : ℝ → Fin 4 → Fin 4 → Pt 4 → ℂ}
  {W : Set (ℝ × Pt 4)} {h : Metric 4} {f : TwoForm 4} {B : Fin 4 → Fin 4 → Pt 4 → ℂ}
local notation "gK" => gKN M a Q
local notation "giK" => giKN M a Q
local notation "EK" => knE M a Q
local notation "ΘK" => knTh M a Q
local notation "FK" => faradayKN a Q

theorem ExactVacuumAtlas.EinsteinMaxwell.NP.lin_maxwell_combo_neg (hK : KNFam M a Q g gi F E Θ W) (ht : NPTangent g F E W h f B) {x : Pt 4}
    (hx0 : ((0 : ℝ), x) ∈ W) :
    fdir EK 3 (srcS4 FK f gK giK h EK ΘK B) x
        + (2 * npPi gK giK EK ΘK x + npAlpha gK giK EK ΘK x + npBetaB gK giK EK ΘK x - npTauB gK giK EK ΘK x)
          * srcS4 FK f gK giK h EK ΘK B x
      - (fdir EK 1 (srcS3 FK f gK giK h EK ΘK B) x
        + (2 * npMu gK giK EK ΘK x + npMuB gK giK EK ΘK x + npGamma gK giK EK ΘK x - npGammaB gK giK EK ΘK x)
          * srcS3 FK f gK giK h EK ΘK B x)
      = 2 * phi1 EK x FK * (2 * psi3Var gK giK h EK B x + fdir EK 0 (fun y => omLVar gK h EK B 1 1 3 y) x
            - fdir EK 2 (fun y => omLVar gK h EK B 1 3 3 y) x
            + (npPiB gK giK EK ΘK x + npTau gK giK EK ΘK x + 3 * npBeta gK giK EK ΘK x - npAlphaB gK giK EK ΘK x)
              * lambdaVar gK h EK B x
            - (3 * npEps gK giK EK ΘK x + npEpsB gK giK EK ΘK x + npRho gK giK EK ΘK x - npRhoB gK giK EK ΘK x)
              * nuVar gK h EK B x)
        - nuVar gK h EK B x * fdir EK 0 (fun z => phi1 EK z FK) x
        + lambdaVar gK h EK B x * fdir EK 2 (fun z => phi1 EK z FK) x := by sorry
