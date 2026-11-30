-- Prove2me | Theorems.hex_cd.hex_59.Thm_GlobalTheory_RowLev_hAf_add_left
-- name    : GlobalTheory.RowLev.hAf_add_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:40:53.450407+00:00
-- url     : https://prove2.me/theorems/cd59f901-a0cb-5825-a5d2-2cb8e4791fcc
-- title:
--   Row Lev: h Af add left
-- statement:
--   The Row Lev construction uses the h Af add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialModChosenPrimesIffMemKg.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialModChosenPrimesIffMemKg.lean#L17-L20

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtIdMulSupNatCastConj
import Definitions.hex_89.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemExtIdSmulIff
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProdLeOfIsRadical
import Definitions.hex_e8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemConjSmulOfAdjoint
import Definitions.hex_61.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialModChosenPrimesIffMemKg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
open GlobalTheory GlobalTheory.RowLev
open Inhab GlobalTheory.Mem.RowsBundle

theorem GlobalTheory.RowLev.hAf_add_left (I : AutInst) (x x' y : Fin I.n → (I.E ⊗[I.F] Af I.F)) :
    hAf I (x + x') y = hAf I x y + hAf I x' y := by sorry
