-- Prove2me | Theorems.hex_b0.hex_d7.Thm_GlobalTheory_IotaDet_aeval_eigen
-- name    : GlobalTheory.IotaDet.aeval_eigen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:42:53.636569+00:00
-- url     : https://prove2.me/theorems/b0d72b75-184f-596a-ad22-b2b7cbfb8111
-- title:
--   Iota Det: aeval eigen
-- statement:
--   The Iota Det construction uses the aeval eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L427-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L427-L439

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet

theorem GlobalTheory.IotaDet.aeval_eigen {R C : Type} [CommRing R] [Field C] [Algebra R C] {h : ℕ}
    (M : Matrix (Fin h) (Fin h) C) (c : C) (u : Fin h → C) (hu : Matrix.toLin' M u = c • u)
    (Q : Polynomial R) : Matrix.toLin' (Polynomial.aeval M Q) u = Polynomial.aeval c Q • u := by sorry
