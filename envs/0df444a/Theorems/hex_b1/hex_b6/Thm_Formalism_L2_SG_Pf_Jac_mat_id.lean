-- Prove2me | Theorems.hex_b1.hex_b6.Thm_Formalism_L2_SG_Pf_Jac_mat_id
-- name    : Formalism.L2.SG.Pf.Jac.mat_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:18:53.388135+00:00
-- url     : https://prove2.me/theorems/b1b6ddf0-ed92-54f7-9422-310020b519b1
-- title:
--   Jac: mat id
-- statement:
--   The Jac construction uses the mat id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L188-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L188-L194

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

theorem Formalism.L2.SG.Pf.Jac.mat_id (H H' N N' X E : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hd : IsUnit H.det)
    (hd' : IsUnit H'.det) (hc : X * H = H * X) :
    H * N * H⁻¹ * X * (H * E * H'⁻¹) * (H' * N' * H'⁻¹)⁻¹ = H * N * (X * E) * (H' * N')⁻¹ := by sorry
