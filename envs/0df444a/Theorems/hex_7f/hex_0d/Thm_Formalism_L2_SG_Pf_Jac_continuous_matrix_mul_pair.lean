-- Prove2me | Theorems.hex_7f.hex_0d.Thm_Formalism_L2_SG_Pf_Jac_continuous_matrix_mul_pair
-- name    : Formalism.L2.SG.Pf.Jac.continuous_matrix_mul_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:18:49.049341+00:00
-- url     : https://prove2.me/theorems/7f0ded87-b185-556e-9624-49122c3112a1
-- title:
--   Jac: continuous matrix mul pair
-- statement:
--   The Jac construction uses the continuous matrix mul pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L33-L36

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.Jac.continuous_matrix_mul_pair : Continuous fun p : Mt k r × Mt k r => (fun i j => (Matrix.of p.1 * Matrix.of p.2) i j : Mt k r) := by sorry
