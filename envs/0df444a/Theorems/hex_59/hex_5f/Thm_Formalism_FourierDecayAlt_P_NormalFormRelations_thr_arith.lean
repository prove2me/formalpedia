-- Prove2me | Theorems.hex_59.hex_5f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_thr_arith
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.thr_arith
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:57:49.458484+00:00
-- url     : https://prove2.me/theorems/595f463d-c099-54f1-9ad4-c4f8d1cabf20
-- title:
--   Normal Form Relations: thr arith
-- statement:
--   The Normal Form Relations construction uses the thr arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NfTieHatSOf.lean#L19-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NfTieHatSOf.lean#L19-L46

import Definitions.hex_69.hex_34.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
import Definitions.hex_13.hex_37.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFFinal
import Definitions.hex_ae.hex_36.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_Vander
import Definitions.hex_a5.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNS
import Definitions.hex_a0.hex_45.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NfTieHatSOf
import Theorems.hex_58.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBE_thr_arith
import Theorems.hex_20.hex_84.Thm_Formalism_FourierDecayAlt_P_Topx2_thr_arith

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.MainStatements.NFTie
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
noncomputable section

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.thr_arith (CcL Cb R x W o s d A : ℝ) (hR : 0 ≤ R) (hx : 1 ≤ x) (hW : 0 ≤ W) (ho : o ≤ Cb * W * x)
    (hs : s ≤ o) (hd : d ≤ o) (hA : (|CcL| + 12 + 8 * |Cb|) * (R + 1) ^ 4 * (W * x ^ 2 + x ^ 3) ≤ A) :
    CcL * (R + 1) ^ 4 * (W * x ^ 2 + x ^ 3) ≤ A ∧ 12 * (R + 1) * x ^ 2 + 6 * R * d + 0 ≤ A - (2 * R + 2) * s := by sorry
