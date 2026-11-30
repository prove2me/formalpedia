-- Prove2me | Theorems.hex_60.hex_97.Thm_GlobalTheory_CompactDS_compress_type
-- name    : GlobalTheory.CompactDS.compress_type
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:48:44.863596+00:00
-- url     : https://prove2.me/theorems/6097352a-50ac-51fa-b466-134bd26273a1
-- title:
--   Compact DS: compress type
-- statement:
--   The Compact DS construction uses the compress type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L80-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L80-L112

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem GlobalTheory.CompactDS.compress_type {T : Matrix (Fin N) (Fin N) ℂ → (E →L[ℂ] E)} (hT : IsURepOn (UJset (allPos N)) T)
    {Λ : Fin N → ℝ} {S : Submodule ℂ E} (hS : IsKTypeOf (allPos N) T Λ S) :
    Nontrivial S ∧ IsURepOn (UJset (allPos N)) (compress T S) ∧ IsKTypeOf (allPos N) (compress T S) Λ ⊤ := by sorry
