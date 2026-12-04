-- Prove2me | Theorems.hex_db.hex_30.Thm_Formalism_FourierDecayAlt_P_CutBP_pairing_truncation_locality
-- name    : Formalism.FourierDecayAlt.P.CutBP.pairing_truncation_locality
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:20:57.173337+00:00
-- url     : https://prove2.me/theorems/db3058be-1ed7-5575-beb7-3b6181474e52
-- title:
--   Cut BP: pairing truncation locality
-- statement:
--   The Cut BP construction uses the pairing truncation locality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFId.lean#L114-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFId.lean#L114-L159

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.pairing_truncation_locality (p : KB.Pl P Wp Wq) {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : B.CkOn ⊤ (B.GV P.k P.r) F)
    {χ χ' : ℝ → ℝ} (hχ' : C6.IsCut0 χ') {δ₀ δ : ℝ} (hδ : δ₀ < δ) (h0 : ∀ x, x < δ → χ x = 0)
    (h1 : ∀ x, δ₀ ≤ x → χ' x = 1) (w : List C.Letter) {ε : ℝ} (hε : 0 < ε) :
    pair0 p (D.cutF p.T.base χ' F ε) (D.cutF p.T.base χ F ε) w = pair0 p F (D.cutF p.T.base χ F ε) w := by sorry
