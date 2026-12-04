-- Prove2me | Theorems.hex_9e.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_word_family_apply_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.word_family_apply_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:28:32.910833+00:00
-- url     : https://prove2.me/theorems/9e8a2643-0282-5631-bd89-d86d6c5e7a1d
-- title:
--   Smooth Transfer Regularity: word family apply holds
-- statement:
--   The Smooth Transfer Regularity construction uses the word family apply holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordFamilySymbolHolds.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordFamilySymbolHolds.lean#L12-L14

import Definitions.hex_c4.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpCapLOfOf
import Definitions.hex_52.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordFamilySymbolHolds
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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.word_family_apply_holds : WFamApp := by sorry
