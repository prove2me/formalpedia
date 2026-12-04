-- Prove2me | Theorems.hex_aa.hex_99.Thm_Formalism_FourierDecayAlt_P_CutBP_PolTop_diff_operator_apply_linear
-- name    : Formalism.FourierDecayAlt.P.CutBP.PolTop.diff_operator_apply_linear
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:41:49.463835+00:00
-- url     : https://prove2.me/theorems/aa998efe-4e56-59ef-8700-11ff39396c47
-- title:
--   Pol Top: diff operator apply linear
-- statement:
--   The Pol Top construction uses the diff operator apply linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L144-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L144-L155

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.PolTop
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.PolTop.diff_operator_apply_linear {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (Θ : B.DiffOp k r Wp Wq) {F₁ F₂ : B.Mat k r → (Wq →L[ℂ] Wp)}
    (h₁ : B.CkOn ⊤ (B.GV k r) F₁) (h₂ : B.CkOn ⊤ (B.GV k r) F₂) (a b : ℂ) :
    ∀ g ∈ B.GV k r, B.opApply Θ (fun x => a • F₁ x + b • F₂ x) g =
      a • B.opApply Θ F₁ g + b • B.opApply Θ F₂ g := by sorry
