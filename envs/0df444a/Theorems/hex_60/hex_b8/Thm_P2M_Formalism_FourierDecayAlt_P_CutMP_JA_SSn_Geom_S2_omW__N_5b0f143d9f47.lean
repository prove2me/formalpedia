-- Prove2me | Theorems.hex_60.hex_b8.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S2_omW__N_5b0f143d9f47
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S2_omW__N_5b0f143d9f47
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:56:07.762393+00:00
-- url     : https://prove2.me/theorems/60b816af-dac4-5b58-b0b9-e82c1af0f35d
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S2 om W  N 5b0f143d9f47: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S2 om W  N 5b0f143d9f47
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S2 om W  N 5b0f143d9f47 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S2 om W  N 5b0f143d9f47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GeometryEquivarianceFirstVector.lean#L40-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GeometryEquivarianceFirstVector.lean#L40-L54

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum
import Definitions.hex_70.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_FixOfPos
import Definitions.hex_91.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceFirstVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S2
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S2_omW__N_5b0f143d9f47 {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {n n' : B.Mat k r}
    (hn : n ∈ Nset k r) (hn' : n' ∈ Nset k r) {g : B.Mat k r} (hg : g ∈ B.GV k r) :
    omW' k r z z' (n * g * n') = omW' k r z z' g := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Geom».«S2».«omW'_N» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S2_omW__N_5b0f143d9f47
