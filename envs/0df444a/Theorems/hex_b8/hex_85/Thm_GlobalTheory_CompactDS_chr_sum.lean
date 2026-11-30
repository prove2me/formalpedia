-- Prove2me | Theorems.hex_b8.hex_85.Thm_GlobalTheory_CompactDS_chr_sum
-- name    : GlobalTheory.CompactDS.chr_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:49:01.239346+00:00
-- url     : https://prove2.me/theorems/b88572f9-f815-5821-b822-663a2898dc49
-- title:
--   Compact DS: chr sum
-- statement:
--   The Compact DS construction uses the chr sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L124-L129

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}

theorem GlobalTheory.CompactDS.chr_sum {T : Type} (s : Finset T) (μ : T → Fin N → ℝ) (θ : Fin N → ℝ) :
    chr (∑ t ∈ s, μ t) θ = ∏ t ∈ s, chr (μ t) θ := by sorry
