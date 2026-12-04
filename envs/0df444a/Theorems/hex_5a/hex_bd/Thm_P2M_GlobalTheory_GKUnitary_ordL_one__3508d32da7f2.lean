-- Prove2me | Theorems.hex_5a.hex_bd.Thm_P2M_GlobalTheory_GKUnitary_ordL_one__3508d32da7f2
-- name    : P2M_GlobalTheory_GKUnitary_ordL_one__3508d32da7f2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:12.94197+00:00
-- url     : https://prove2.me/theorems/5abd9723-6d96-58bc-84dd-5eb95f60faf4
-- title:
--   P2 M Global Theory GKUnitary ord L one  3508d32da7f2: P2 M Global Theory GKUnitary ord L one  3508d32da7f2
-- statement:
--   The P2 M Global Theory GKUnitary ord L one  3508d32da7f2 construction uses the P2 M Global Theory GKUnitary ord L one  3508d32da7f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChiDeltaUConjLongSimpleReflectionUnitary.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChiDeltaUConjLongSimpleReflectionUnitary.lean#L39-L40

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_81.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiDeltaUConjLongSimpleReflectionUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
open GlobalTheory
open GlobalTheory.GKUnitary

theorem P2M_GlobalTheory_GKUnitary_ordL_one__3508d32da7f2 {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] : ordL (1 : L) = 0 := by sorry

alias «GlobalTheory».«GKUnitary».«ordL_one'» := P2M_GlobalTheory_GKUnitary_ordL_one__3508d32da7f2
