-- Prove2me | Theorems.hex_90.hex_bf.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S5_phi_iso__559e7791af26
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S5_phi_iso__559e7791af26
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:05:24.913591+00:00
-- url     : https://prove2.me/theorems/90bf58e7-7493-56a0-bc90-bd70d43a4804
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S5 phi iso  559e7791af26: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S5 phi iso  559e7791af26
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S5 phi iso  559e7791af26 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S5 phi iso  559e7791af26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMulVecFactorization.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMulVecFactorization.lean#L119-L127

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_9a.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMulVecFactorization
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S5
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S5_phi_iso__559e7791af26 {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {y : B.Mat k r} (hy : y ∈ B.GV k r)
    (hd : (Zhat k r z z' y).det ≠ 0) {u : Fin (2 * r + k + 1) → ℂ} (huW : u ∈ Wsp k r z')
    (huo : herm (Hpk k r) u (omW' k r z z' y) = 0) :
    herm (Hpk k r) (Phi k r z z' y *ᵥ u) (Phi k r z z' y *ᵥ u) = herm (Hpk k r) u u := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Geom».«S5».«phi_iso'» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S5_phi_iso__559e7791af26
