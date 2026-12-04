-- Prove2me | Theorems.hex_68.hex_a7.Thm_GlobalTheory_RankOneMatrix_R1cond_of_colCond
-- name    : GlobalTheory.RankOneMatrix.R1cond_of_colCond
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:00:18.273662+00:00
-- url     : https://prove2.me/theorems/68a7e4e0-4985-5ecd-b972-924a3d972458
-- title:
--   Rank One Matrix: R1cond of col Cond
-- statement:
--   The Rank One Matrix construction uses the R1cond of col Cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemR1IffLocalHom.lean#L62-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemR1IffLocalHom.lean#L62-L87

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_3b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemR1IffLocalHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
open GlobalTheory GlobalTheory.RankOneMatrix
variable {E : Type} [Field E] {M c : ℕ}

theorem GlobalTheory.RankOneMatrix.R1cond_of_colCond {x : Sp E (M + c) ≃ₗ[E] Sp E (M + c)} (h : ColCond x) : Loc.R1cond E M c x := by sorry
