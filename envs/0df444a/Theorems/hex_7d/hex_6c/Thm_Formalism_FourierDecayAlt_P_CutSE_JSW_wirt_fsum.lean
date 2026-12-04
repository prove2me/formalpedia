-- Prove2me | Theorems.hex_7d.hex_6c.Thm_Formalism_FourierDecayAlt_P_CutSE_JSW_wirt_fsum
-- name    : Formalism.FourierDecayAlt.P.CutSE.JSW.wirt_fsum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:08:04.605821+00:00
-- url     : https://prove2.me/theorems/7d6c79c2-2ec6-5989-91b5-fdac811849d2
-- title:
--   JSW: wirt fsum
-- statement:
--   The JSW construction uses the wirt fsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L103-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L103-L114

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.JSW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutSE.JSW.wirt_fsum {ι : Type*} (u : Finset ι) (l : Fin m) (F : ι → (Fin m → ℂ) → E) (c : Fin m → ℂ)
    (hF : ∀ i ∈ u, DifferentiableAt ℝ (F i) c) :
    Formalism.QuantumDeterminants.wirt l (fun c' => ∑ i ∈ u, F i c') c = ∑ i ∈ u, Formalism.QuantumDeterminants.wirt l (F i) c ∧
      Formalism.QuantumDeterminants.wirtBar l (fun c' => ∑ i ∈ u, F i c') c = ∑ i ∈ u, Formalism.QuantumDeterminants.wirtBar l (F i) c := by sorry
