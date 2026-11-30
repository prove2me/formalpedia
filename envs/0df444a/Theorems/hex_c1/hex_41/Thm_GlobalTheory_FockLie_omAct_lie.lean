-- Prove2me | Theorems.hex_c1.hex_41.Thm_GlobalTheory_FockLie_omAct_lie
-- name    : GlobalTheory.FockLie.omAct_lie
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:57:59.762594+00:00
-- url     : https://prove2.me/theorems/c141985c-2585-5ea3-bb2c-0d9ab6581975
-- title:
--   Fock Lie: om Act lie
-- statement:
--   The Fock Lie construction uses the om Act lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockQuadraticActionMapLieBracket.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockQuadraticActionMapLieBracket.lean#L60-L80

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

theorem GlobalTheory.FockLie.omAct_lie (p q r s : ℕ) (Y Z : Matrix (Ln p q r s) (Ln p q r s) ℂ) :
    omAct p q r s (Y * Z - Z * Y) =
      omAct p q r s Y * omAct p q r s Z - omAct p q r s Z * omAct p q r s Y := by sorry
