-- Prove2me | Theorems.hex_7f.hex_77.Thm_Formalism_FourierDecayAlt_P_CutEX_MkTopPf_pt_eq
-- name    : Formalism.FourierDecayAlt.P.CutEX.MkTopPf.pt_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:36:18.416531+00:00
-- url     : https://prove2.me/theorems/7f77ef32-6dfd-5cc7-91ea-05f8ee9a1fe7
-- title:
--   Mk Top Pf: pt eq
-- statement:
--   The Mk Top Pf construction uses the pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkTop.lean#L23-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkTop.lean#L23-L43

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_36.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpNormPiLe
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Definitions.hex_06.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkCpt
import Definitions.hex_c7.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMK2
import Definitions.hex_42.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopKr
import Definitions.hex_2e.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMKTop
import Definitions.hex_da.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTop
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_a7.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx3_R_pt_eq
import Theorems.hex_1f.hex_8d.Thm_Formalism_FourierDecayAlt_P_PBH_pt_eq
import Theorems.hex_43.hex_f7.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OJ_pt_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX Formalism.FourierDecayAlt.P.CutEX.MkTopPf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.CutEX.MkTopPf.pt_eq (Z : Matrix (Fin p) (Fin p) ℂ) (y h h'' : B.Mat k ρ) (hH : h''ᴴ * Hpk k ρ * h'' = Hpk k ρ)
    (a x' : U.RC k p ρ) (u : G.UT p → ℂ) :
    U.Rn k p ρ (-a) * U.embG k p ρ h⁻¹ * U.mMap k p ρ Z y *
        (U.embG k p ρ 1 * U.muP k p ρ (G.upper u) * U.Rn k p ρ (rcAct h'' x')) * U.embG k p ρ h'' =
      PBI.psiC ((a, x'), (Matrix.of.symm (Z * G.upper u), Matrix.of.symm (h⁻¹ * y * h''))) := by sorry
