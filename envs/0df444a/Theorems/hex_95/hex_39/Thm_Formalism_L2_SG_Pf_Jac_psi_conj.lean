-- Prove2me | Theorems.hex_95.hex_39.Thm_Formalism_L2_SG_Pf_Jac_psi_conj
-- name    : Formalism.L2.SG.Pf.Jac.psi_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:18:59.156218+00:00
-- url     : https://prove2.me/theorems/9539b101-6632-577d-afe8-5f7c85932629
-- title:
--   Jac: psi conj
-- statement:
--   The Jac construction uses the psi conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L196-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L196-L227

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

theorem Formalism.L2.SG.Pf.Jac.psi_conj {φ : Mt k r → ℝ≥0∞} (hφ : Measurable φ) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (hT : 0 < Tz k r z) (hz' : inWb k r z') (hT' : 0 < Tz k r z') {H H' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hH : H ∈ UWset k r z) (hH' : H' ∈ UWset k r z') (c : Fin r → ℂ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    ∫⁻ n, ∫⁻ n', φ (fun i j => (Matrix.of n * bigCell k r c 1 * (H * Formalism.FourierDecayAlt.B2.embWb k r M * H'⁻¹) *
      (Matrix.of n')⁻¹) i j) ∂(N1 k r) ∂(N1 k r) =
    ∫⁻ n, ∫⁻ n', φ (fun i j => (H * Matrix.of n * bigCell k r c M * (H' * Matrix.of n')⁻¹) i j) ∂(N1 k r) ∂(N1 k r) := by sorry
