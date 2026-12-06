-- Prove2me | Theorems.hex_73.hex_a2.Thm_GlobalTheory_KSplit_mapB_mem_indSp
-- name    : GlobalTheory.KSplit.mapB_mem_indSp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:05:45.853127+00:00
-- url     : https://prove2.me/theorems/73a2a605-4eeb-5355-aa82-dbfde987c39d
-- title:
--   KSplit: map B mem ind Sp
-- statement:
--   The KSplit construction uses the map B mem ind Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwiningMapIntoInducedRight.lean#L43-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwiningMapIntoInducedRight.lean#L43-L93

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix Filter Topology
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
open GlobalTheory GlobalTheory.KSplit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.KSplit.mapB_mem_indSp : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a a' : ℕ) (α β : kˣ →* ℂˣ) (l : (Matrix (Fin a') (Fin a') k → ℂ) → ℂ), IsSmU α →
    IsEqv (α / β) (((a + a' : ℕ) : ℂ) / 2) l → ∀ Ψ ∈ SB (Matrix (Fin a') (Fin (a + a')) k),
      mapB a l (α / β) α Ψ ∈ indSp a a' α β := by sorry
