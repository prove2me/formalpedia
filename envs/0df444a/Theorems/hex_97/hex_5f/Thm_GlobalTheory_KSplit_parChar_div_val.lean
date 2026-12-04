-- Prove2me | Theorems.hex_97.hex_5f.Thm_GlobalTheory_KSplit_parChar_div_val
-- name    : GlobalTheory.KSplit.parChar_div_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:43:26.917634+00:00
-- url     : https://prove2.me/theorems/975fd1e9-48cb-51b6-8700-6fd7a7b71049
-- title:
--   KSplit: par Char div val
-- statement:
--   The KSplit construction uses the par Char div val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedRepresentationIrreducible.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedRepresentationIrreducible.lean#L19-L29

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedScalarIrreducible
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
open GlobalTheory GlobalTheory.KSplit
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.RankFibre
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.KSplit.parChar_div_val (a a' : ℕ) (α β : kˣ →* ℂˣ) (p : parab k (blocks a a')) (A : GL (Fin a) k) (D : GL (Fin a') k)
    (hp : leviProj k (blocks a a') p = leviTwo k (Fin a) (Fin a') (A, D)) :
    (parChar (α * β⁻¹) β a a' p : ℂ) =
      (α (gdet A) : ℂ) * β (gdet D) * apow (gdet A) ((a' : ℂ) / 2) * apow (gdet D) (-(a : ℂ) / 2) := by sorry
