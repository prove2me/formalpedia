-- Prove2me | Theorems.hex_d3.hex_64.Thm_Formalism_FourierDecayAlt_P_CutBP_word_le_opOrder
-- name    : Formalism.FourierDecayAlt.P.CutBP.word_le_opOrder
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T06:21:41.376071+00:00
-- url     : https://prove2.me/theorems/d364d6ee-7dca-563a-9964-d2a74daa676c
-- title:
--   Cut BP: word le op Order
-- statement:
--   The Cut BP construction uses the word le op Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFApxDomThQ.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFApxDomThQ.lean#L34-L39

import Definitions.hex_5d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDCCLower
import Definitions.hex_bd.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDomThQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.word_le_opOrder {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (Θ : B.DiffOp k r Wp Wq) :
    ∀ T ∈ Θ, T.word.length ≤ B.opOrder Θ := by sorry
