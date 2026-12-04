-- Prove2me | Theorems.hex_b0.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_fold_adj
-- name    : Formalism.FourierDecayAlt.P.CutMP.ER.fold_adj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:03:33.999171+00:00
-- url     : https://prove2.me/theorems/b09844bf-45b0-5976-a01d-2bcc13fc1ff3
-- title:
--   ER: fold adj
-- statement:
--   The ER construction uses the fold adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutER.lean#L151-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutER.lean#L151-L171

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.ER.fold_adj (hA : CapAdj) (hF : CapThFacts) (hB : BetaCongr) (hSm : CVSmooth) (hCC : CVCC) (hSu : CVSupp)
    (D : B.RealPlaceData k r Wp Wq) {A : ℝ} (hAB : B.AB k r ≤ A) {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : conj s = s) :
    ∀ (a : List (Bool × ℝ)) (H H' : B.Mat k r → (Wq →L[ℂ] Wp)),
      Good D A (a.length * (2 * r + k + 1) + (2 * r + k + 1 + 5)) c H →
      Good D A (a.length * (2 * r + k + 1) + (2 * r + k + 1 + 5)) c H' →
      B.beta D (a.foldr (opL k r s) H) H' = B.beta D H (a.reverse.foldr (opL k r s) H')
  := by sorry
