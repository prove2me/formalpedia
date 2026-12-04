-- Prove2me | Theorems.hex_5f.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutSE_wtI_real
-- name    : Formalism.FourierDecayAlt.P.CutSE.wtI_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:09:08.25786+00:00
-- url     : https://prove2.me/theorems/5fc1397d-67d0-58f7-a45b-0cf8810a0262
-- title:
--   Cut SE: wt I real
-- statement:
--   The Cut SE construction uses the wt I real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceAsm.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceAsm.lean#L140-L142

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.wtI_real (i : Fin (r + 1)) (c' : Cf r i) : wtI i c' = ((‖wtI i c'‖ : ℝ) : ℂ) := by sorry
