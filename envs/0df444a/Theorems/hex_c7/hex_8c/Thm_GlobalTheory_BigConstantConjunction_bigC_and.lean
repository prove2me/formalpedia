-- Prove2me | Theorems.hex_c7.hex_8c.Thm_GlobalTheory_BigConstantConjunction_bigC_and
-- name    : GlobalTheory.BigConstantConjunction.bigC_and
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:58:43.445322+00:00
-- url     : https://prove2.me/theorems/c78cdc00-6276-5b10-b306-30d73c4d96d9
-- title:
--   Big Constant Conjunction: big C and
-- statement:
--   The Big Constant Conjunction construction uses the big C and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigCAnd.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigCAnd.lean#L9-L22

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_7a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCAnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BigConstantConjunction

theorem GlobalTheory.BigConstantConjunction.bigC_and : ∀ {Q Q' : GlobalTheory.SumSize.ChQ}, (GlobalTheory.SumSize.BigC fun {D : Formalism.BasicNotions.D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : Formalism.L2.DIV.FamIn (Formalism.BasicNotions.Rows.Data.LL (Formalism.BasicNotions.D7.what₂ D)) Γ Pl0 T (Formalism.BasicNotions.Ranks.m (Formalism.BasicNotions.D7.R D))} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks (Formalism.BasicNotions.Rows.Data.LL (Formalism.BasicNotions.D7.what₂ D))] {R : Formalism.IndefR.Links.RealDat D A Ks} ↦ Q) → (GlobalTheory.SumSize.BigC fun {D : Formalism.BasicNotions.D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : Formalism.L2.DIV.FamIn (Formalism.BasicNotions.Rows.Data.LL (Formalism.BasicNotions.D7.what₂ D)) Γ Pl0 T (Formalism.BasicNotions.Ranks.m (Formalism.BasicNotions.D7.R D))} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks (Formalism.BasicNotions.Rows.Data.LL (Formalism.BasicNotions.D7.what₂ D))] {R : Formalism.IndefR.Links.RealDat D A Ks} ↦ Q') → GlobalTheory.SumSize.BigC fun {D : Formalism.BasicNotions.D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : Formalism.L2.DIV.FamIn (Formalism.BasicNotions.Rows.Data.LL (Formalism.BasicNotions.D7.what₂ D)) Γ Pl0 T (Formalism.BasicNotions.Ranks.m (Formalism.BasicNotions.D7.R D))} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks (Formalism.BasicNotions.Rows.Data.LL (Formalism.BasicNotions.D7.what₂ D))] {R : Formalism.IndefR.Links.RealDat D A Ks} (F : Formalism.IndefR.Links.Face D A) (ch : GlobalTheory.RowTest.Choice R) (C b : ℝ) ↦ Q F ch C b ∧ Q' F ch C b := by sorry
