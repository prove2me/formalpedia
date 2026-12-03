-- Prove2me | Theorems.hex_91.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBI_nco_xco
-- name    : Formalism.FourierDecayAlt.P.PBI.nco_xco
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:11:40.49681+00:00
-- url     : https://prove2.me/theorems/915bcaea-f762-50bd-960b-f74355c20283
-- title:
--   PBI: nco xco
-- statement:
--   The PBI construction uses the nco xco property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsMeasurableSection.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsMeasurableSection.lean#L145-L147

import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)

theorem Formalism.FourierDecayAlt.P.PBI.nco_xco (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) (d : Fin (r + 1)) :
    hco T' (nco T T' Zm) (xco T T' Zm d) = 0 := by sorry
