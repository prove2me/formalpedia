-- Prove2me | Theorems.hex_a3.hex_de.Thm_GlobalTheory_CompactDS_cdom_sum
-- name    : GlobalTheory.CompactDS.cdom_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:06:41.761111+00:00
-- url     : https://prove2.me/theorems/a3de96f0-58e2-5216-8f6a-b090a016fe9b
-- title:
--   Compact DS: cdom sum
-- statement:
--   The Compact DS construction uses the cdom sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L172-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L172-L177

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

theorem GlobalTheory.CompactDS.cdom_sum {ε : Fin N → Bool} {T : Type} (s : Finset T) {μ Λ : T → Fin N → ℝ}
    (h : ∀ t, CDom ε (μ t) (Λ t)) : CDom ε (∑ t ∈ s, μ t) (∑ t ∈ s, Λ t) := by sorry
