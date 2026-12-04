-- Prove2me | Theorems.hex_6d.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CapWP_capGens_lie
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.capGens_lie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:28:22.003049+00:00
-- url     : https://prove2.me/theorems/6d83a308-739e-5244-b3b5-e2ba7f879ad2
-- title:
--   Cap WP: cap Gens lie
-- statement:
--   The Cap WP construction uses the cap Gens lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L223-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L223-L230

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP
variable {k r : ℕ}
variable {t : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.capGens_lie (Zg : Fin t → Fin t → B.Mat k r) (σ : Equiv.Perm (Fin t)) :
    ∀ gn ∈ capGens Zg σ, ∀ dX ∈ gn.2, B.inLie k r dX.2 := by sorry
