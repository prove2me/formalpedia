-- Prove2me | Theorems.hex_68.hex_aa.Thm_GlobalTheory_KSplit_indSp_eq_indScal
-- name    : GlobalTheory.KSplit.indSp_eq_indScal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:40:01.490577+00:00
-- url     : https://prove2.me/theorems/68aa9026-d94a-5687-a76b-cf11f2d75577
-- title:
--   KSplit: ind Sp eq ind Scal
-- statement:
--   The KSplit construction uses the ind Sp eq ind Scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedRepresentationIrreducible.lean#L31-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedRepresentationIrreducible.lean#L31-L61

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

theorem GlobalTheory.KSplit.indSp_eq_indScal (a a' : ℕ) (α β : kˣ →* ℂˣ) : indSp a a' α β = indScal (α * β⁻¹) β a a' := by sorry
