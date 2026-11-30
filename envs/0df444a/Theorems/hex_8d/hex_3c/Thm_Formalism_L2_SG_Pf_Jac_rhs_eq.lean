-- Prove2me | Theorems.hex_8d.hex_3c.Thm_Formalism_L2_SG_Pf_Jac_rhs_eq
-- name    : Formalism.L2.SG.Pf.Jac.rhs_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:19:02.035643+00:00
-- url     : https://prove2.me/theorems/8d3ce46f-1482-5854-8194-dcf42f8f24e1
-- title:
--   Jac: rhs eq
-- statement:
--   The Jac construction uses the rhs eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L132-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L132-L170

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

theorem Formalism.L2.SG.Pf.Jac.rhs_eq {φ : Mt k r → ℝ≥0∞} (hφ : Measurable φ) (μW μW' : Measure (Mt k r)) [SFinite μW] [SFinite μW']
    {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) (x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    ∫⁻ s, ∫⁻ s', φ (fun i j => (Matrix.of s * x * (Matrix.of s')⁻¹) i j)
      ∂(Formalism.MainNotions.S.muS μW' (Formalism.MainNotions.S.haarLie (Nset k r) κ)) ∂(Formalism.MainNotions.S.muS μW (Formalism.MainNotions.S.haarLie (Nset k r) κ))
    = κ * κ * Jint φ μW μW' x := by sorry
