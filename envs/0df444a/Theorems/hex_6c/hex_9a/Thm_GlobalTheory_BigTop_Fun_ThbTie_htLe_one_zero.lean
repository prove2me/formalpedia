-- Prove2me | Theorems.hex_6c.hex_9a.Thm_GlobalTheory_BigTop_Fun_ThbTie_htLe_one_zero
-- name    : GlobalTheory.BigTop.Fun.ThbTie.htLe_one_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:55:09.52587+00:00
-- url     : https://prove2.me/theorems/6c9a2d05-67b1-5c6f-bcbf-97ed74776003
-- title:
--   Thb Tie: ht Le one zero
-- statement:
--   The Thb Tie construction uses the ht Le one zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaBoundFittedIdentity.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaBoundFittedIdentity.lean#L24-L33

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_38.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FittedTiesBoundEventualStatement
import Definitions.hex_eb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBoundFittedIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.ThbTie

theorem GlobalTheory.BigTop.Fun.ThbTie.htLe_one_zero {K : Type} [Field K] [NumberField K] [StarRing K] {B : ℝ} (hB : 0 ≤ B) :
    Formalism.PairingDivisionLocalBalance.HtLe (fun _ => (0 : ℤ)) (1 : K) B := by sorry
