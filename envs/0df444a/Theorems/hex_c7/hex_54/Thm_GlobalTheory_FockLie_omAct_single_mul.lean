-- Prove2me | Theorems.hex_c7.hex_54.Thm_GlobalTheory_FockLie_omAct_single_mul
-- name    : GlobalTheory.FockLie.omAct_single_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:28:55.913913+00:00
-- url     : https://prove2.me/theorems/c7545577-165d-5f1e-8de0-68cee497865f
-- title:
--   Fock Lie: om Act single mul
-- statement:
--   The Fock Lie construction uses the om Act single mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockQuadraticActionMapLieBracket.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockQuadraticActionMapLieBracket.lean#L52-L58

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivPderivCommFock
import Definitions.hex_a2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockQuadraticActionMapLieBracket
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.FockLie

theorem GlobalTheory.FockLie.omAct_single_mul {p q r s : ℕ} (i j k l : Ln p q r s) (x y : ℂ) :
    omAct p q r s (Matrix.single i j x * Matrix.single k l y) =
      (x * y) • (if j = k then omE i l else 0) := by sorry
