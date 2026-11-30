-- Prove2me | Theorems.hex_c5.hex_7d.Thm_Formalism_FourierDecayAlt_P_TLA_W4_key
-- name    : Formalism.FourierDecayAlt.P.TLA.W4.key
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:39:26.938068+00:00
-- url     : https://prove2.me/theorems/c57d2eec-dedf-562e-9265-2462c5ae0a83
-- title:
--   W4: key
-- statement:
--   The W4 construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatrixUnitZeroZeroEqInsert.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatrixUnitZeroZeroEqInsert.lean#L98-L114

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.W4
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.Fr4
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.TLA.W4.key {a : S} {M : M2 (SlopeTestRemainingChoices S A)} {F G0 : SlopeTestRemainingChoices S A} (T : M2 A) (hM : FreeOf2 a M) (hG : FreeOf a (F * G0))
    (hFV : Commute F (ins a (lift0 T))) (col : Fin 2 → SlopeTestRemainingChoices S A) (h0 : (M * (lift0 T : M2 (SlopeTestRemainingChoices S A))) 0 0 = col 0)
    (h1 : (M * (lift0 T : M2 (SlopeTestRemainingChoices S A))) 1 0 = col 1) (e : Ix S) :
    (ins a M * F * (ins a (lift0 T) * G0)) e e1 = ((∑ i : Fin 2, (eU a i 0 : SlopeTestRemainingChoices S A) * col i) * (F * G0)) e e1 := by sorry
