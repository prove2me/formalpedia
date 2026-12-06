-- Prove2me | Theorems.hex_a9.hex_e3.Thm_Formalism_FourierDecayAlt_P_CutHL_x0_sub_tau_formula
-- name    : Formalism.FourierDecayAlt.P.CutHL.x0_sub_tau_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:11:00.267508+00:00
-- url     : https://prove2.me/theorems/a9e3ed95-cfbc-5ea2-9dbf-a535e67d758b
-- title:
--   Cut HL: x0 sub tau formula
-- statement:
--   The Cut HL construction uses the x0 sub tau formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L65-L75

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_82.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M1
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_7a.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBH_M1
import Theorems.hex_f7.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBH_M2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.CutHL.x0_sub_tau_formula (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} (hZ : Z.det ≠ 0) {τ τ' : ℂ} (hτ : τ ≠ 0)
    (hτ' : τ' ≠ 0) (γ : B.Mat k (r - (j + 1))) :
    x0 k r j hj Z τ' γ = x0 k r j hj Z τ γ + (τ' - τ) • M1 k r j hj +
      ((star τ')⁻¹ - (star τ)⁻¹) • M2 k r j hj := by sorry
