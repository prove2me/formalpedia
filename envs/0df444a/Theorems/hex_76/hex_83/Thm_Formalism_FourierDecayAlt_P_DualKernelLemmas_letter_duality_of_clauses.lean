-- Prove2me | Theorems.hex_76.hex_83.Thm_Formalism_FourierDecayAlt_P_DualKernelLemmas_letter_duality_of_clauses
-- name    : Formalism.FourierDecayAlt.P.DualKernelLemmas.letter_duality_of_clauses
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T13:04:13.302736+00:00
-- url     : https://prove2.me/theorems/76839453-737a-4b5b-bbc7-11e6259041fd
-- title:
--   Dual Kernel Lemmas: letter duality of clauses
-- statement:
--   The Dual Kernel Lemmas construction uses the letter duality of clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DualKernelLemmas.lean#L63-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DualKernelLemmas.lean#L63-L63

import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_18.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteOfEntries
import Definitions.hex_89.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialFlipCommuteDiagScalarOfFree
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Definitions.hex_df.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualKernelLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DualKernelLemmas
open Finset Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities
open scoped Matrix

theorem Formalism.FourierDecayAlt.P.DualKernelLemmas.letter_duality_of_clauses : LetterDualityOfParts := by sorry
