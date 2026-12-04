-- Prove2me | Theorems.hex_64.hex_4b.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_cell_inverse_fixes_vector
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.cell_inverse_fixes_vector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:24.970019+00:00
-- url     : https://prove2.me/theorems/644b3ae0-709e-522f-a070-315fd8fdbc7d
-- title:
--   Capelli Expansion Lemmas: cell inverse fixes vector
-- statement:
--   The Capelli Expansion Lemmas construction uses the cell inverse fixes vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepA.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepA.lean#L28-L36

import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Definitions.hex_5d.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPTop
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_88.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.cell_inverse_fixes_vector (i : Fin (r + 1)) {c : Fin r → ℂ} (hc : c ∈ OmX r) {z : Fin (2 * r + k + 1) → ℂ}
    (hz : inWb k r z) (g : Mx k r) : (wCell k r i c * g)⁻¹ *ᵥ z = g⁻¹ *ᵥ z := by sorry
