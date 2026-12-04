-- Prove2me | Theorems.hex_d7.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_hermitian_adjoint_conj_unitary
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.hermitian_adjoint_conj_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:07:25.979679+00:00
-- url     : https://prove2.me/theorems/d7e47a57-b4e1-5875-8604-9fe1034dd7a9
-- title:
--   TF: hermitian adjoint conj unitary
-- statement:
--   The TF construction uses the hermitian adjoint conj unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L308-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L308-L317

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : B.Mat k r → (W →L[ℂ] W)}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.hermitian_adjoint_conj_unitary {h : B.Mat k r} (hh : h ∈ UH (Hpk k r)) (Z : B.Mat k r) :
    (Hpk k r)⁻¹ * (h * Z * h⁻¹)ᴴ * Hpk k r = h * ((Hpk k r)⁻¹ * Zᴴ * Hpk k r) * h⁻¹ := by sorry
