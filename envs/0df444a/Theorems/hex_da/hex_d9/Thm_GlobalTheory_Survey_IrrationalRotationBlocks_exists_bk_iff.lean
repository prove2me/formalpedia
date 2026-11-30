-- Prove2me | Theorems.hex_da.hex_d9.Thm_GlobalTheory_Survey_IrrationalRotationBlocks_exists_bk_iff
-- name    : GlobalTheory.Survey.IrrationalRotationBlocks.exists_bk_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:59:29.069924+00:00
-- url     : https://prove2.me/theorems/dad9cc88-0e93-5e1a-b85b-54b5a713db30
-- title:
--   Irrational Rotation Blocks: exists bk iff
-- statement:
--   The Irrational Rotation Blocks construction uses the exists bk iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/IrrationalRotationBk.lean#L41-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/IrrationalRotationBk.lean#L41-L60

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7b.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_IrrationalRotationBk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.IrrationalRotationBlocks
open Formalism.BasicNotions NumberField

theorem GlobalTheory.Survey.IrrationalRotationBlocks.exists_bk_iff (D : D7) : (∃ B, (withBk D B).BuRational) ↔ ValuesRational D := by sorry
