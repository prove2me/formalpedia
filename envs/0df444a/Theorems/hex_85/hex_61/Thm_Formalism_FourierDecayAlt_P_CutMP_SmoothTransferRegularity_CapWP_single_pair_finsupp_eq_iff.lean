-- Prove2me | Theorems.hex_85.hex_61.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CapWP_single_pair_finsupp_eq_iff
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.single_pair_finsupp_eq_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:31:32.123621+00:00
-- url     : https://prove2.me/theorems/85611d3a-399f-5874-afaa-f95ee62dd210
-- title:
--   Cap WP: single pair finsupp eq iff
-- statement:
--   The Cap WP construction uses the single pair finsupp eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L60-L69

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.single_pair_finsupp_eq_iff (d l a b : ℕ) :
    (Finsupp.single (0 : Fin 2) d + Finsupp.single (1 : Fin 2) l =
      Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) ↔ d = a ∧ l = b := by sorry
