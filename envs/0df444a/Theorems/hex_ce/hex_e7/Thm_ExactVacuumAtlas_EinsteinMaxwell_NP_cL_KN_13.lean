-- Prove2me | Theorems.hex_ce.hex_e7.Thm_ExactVacuumAtlas_EinsteinMaxwell_NP_cL_KN_13
-- name    : ExactVacuumAtlas.EinsteinMaxwell.NP.cL_KN_13
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-23T10:21:46.570156+00:00
-- url     : https://prove2.me/theorems/cee73f2c-a35b-4358-8cc7-3c27ccf21ece
-- title:
--   KN commutator coefficients cL(·, 1, 3)
-- statement:
--   KN commutator coefficients cL(·, 1, 3)
--
--   Closed forms of cL (knE) (knTh) C 1 3 for C = 0…3 on domReg (as printed).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** KN 对易系数 cL 闭式。
-- source:
--   He Wang, Exact Spacetime Atlas V: From Linearized Einstein–Maxwell Equations to Kerr–Newman Radiation Systems. Local source, no public repository; commit b8cd107a558e153ed41fb4972ac5315499d14778; Atlas/EinsteinMaxwell/NP/KNOmega.lean#L63-L80; SHA-256 c951e138ba281fe843b19757b5ea10c8d02f75cbe3345e789fa129d678bad2ab. Registered definitions: mission/PHYSICS_BOUNDARY.md (§K–§M); literature: P. Hintz, arXiv:2609.33661 (v1); Mark–Yang–Zimmerman–Chen, arXiv:1409.5800 (v1).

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
import Definitions.hex_53.hex_5a.Def_Atlas_EinsteinMaxwell_NP_Riemann
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
open Real Complex
open scoped ComplexConjugate
open ExactVacuumAtlas.EinsteinMaxwell.KN (Sig Del gKN domReg)
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.NP
variable {M a Q : ℝ} {x : Pt 4}

theorem ExactVacuumAtlas.EinsteinMaxwell.NP.cL_KN_13 (hx : x ∈ domReg M a Q) :
    cL (knE M a Q) (knTh M a Q) 0 1 3 x = I * ((a * Real.sin (x 2) : ℝ) : ℂ)
        / (((Real.sqrt 2 : ℝ) : ℂ) * ((Sig a (x 1) (x 2) : ℝ) : ℂ))
      - I * ((a * Real.sin (x 2) : ℝ) : ℂ) / (((Real.sqrt 2 : ℝ) : ℂ) * qbarK a x ^ 2) ∧
    cL (knE M a Q) (knTh M a Q) 1 1 3 x = 0 ∧
    cL (knE M a Q) (knTh M a Q) 2 1 3 x = I * ((a * Real.cos (x 2) * Del M a Q (x 1) : ℝ) : ℂ)
        / ((Sig a (x 1) (x 2) : ℝ) : ℂ) ^ 2
      + ((Del M a Q (x 1) : ℝ) : ℂ) / (2 * ((Sig a (x 1) (x 2) : ℝ) : ℂ) * qK a x) ∧
    cL (knE M a Q) (knTh M a Q) 3 1 3 x = 0 := by sorry
