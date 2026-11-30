-- Prove2me | Theorems.hex_9d.hex_e4.Thm_GlobalTheory_ParallelWitt_finrank_le
-- name    : GlobalTheory.ParallelWitt.finrank_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:52:26.07013+00:00
-- url     : https://prove2.me/theorems/9de4c815-0534-5d1a-a8e9-3cd214b0b1a3
-- title:
--   Parallel Witt: finrank le
-- statement:
--   The Parallel Witt construction uses the finrank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIdxOfParallelSig.lean#L27-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIdxOfParallelSig.lean#L27-L53

import Mathlib
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WittIndexParallel
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_2b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIdxOfParallelSig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.ParallelWitt
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing

theorem GlobalTheory.ParallelWitt.finrank_le (S : HSpace E) {p q : ℕ} (τ : E →+* ℂ) (hs : Formalism.UG.HasSignature (S.gram.map τ) p q)
    (U : Submodule E S.V) (hU : ∀ x ∈ U, ∀ y ∈ U, S.hT x y = 0) : Module.finrank E U ≤ q := by sorry
