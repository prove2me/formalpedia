-- Prove2me | Theorems.hex_49.hex_6a.Thm_GlobalTheory_SymChain_NonZeroAt_typeFrame_bas_inv_val
-- name    : GlobalTheory.SymChain.NonZeroAt.typeFrame_bas_inv_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:31:55.625358+00:00
-- url     : https://prove2.me/theorems/496a46e4-e3cc-4bfd-b9d7-aefa0864e380
-- title:
--   Non Zero At: type Frame bas inv val
-- statement:
--   The Non Zero At construction uses the type Frame bas inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StandardOrderSymmInr.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StandardOrderSymmInr.lean#L22-L31

import Mathlib
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_0c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardOrderSymmInr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum
noncomputable section
open GlobalTheory GlobalTheory.SymChain GlobalTheory.SymChain.NonZeroAt
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ι ι' n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c c' : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SymChain.NonZeroAt.typeFrame_bas_inv_val (ϖ : kˣ) (ord : ι ≃ n ⊕ Fin c) :
    ((typeFrame ϖ ord).bas⁻¹).val =
      diagonal (Sum.elim (fun _ => (1 : k)) fun i : Fin c => ((ϖ : k) ^ (i.val + 1))⁻¹) := by sorry
