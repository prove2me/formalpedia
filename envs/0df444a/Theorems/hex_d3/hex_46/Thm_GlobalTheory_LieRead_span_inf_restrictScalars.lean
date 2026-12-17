-- Prove2me | Theorems.hex_d3.hex_46.Thm_GlobalTheory_LieRead_span_inf_restrictScalars
-- name    : GlobalTheory.LieRead.span_inf_restrictScalars
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:54:59.579914+00:00
-- url     : https://prove2.me/theorems/d3467303-ec17-50e3-ba7c-a884bfc2ea3f
-- title:
--   Lie Read: span inf restrict Scalars
-- statement:
--   The Lie Read construction uses the span inf restrict Scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemistableLatticeRank.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemistableLatticeRank.lean#L34-L50

import Mathlib
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_60.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemistableLatticeRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.LieRead
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieRead

theorem GlobalTheory.LieRead.span_inf_restrictScalars {K : Type} [Field K] [NumberField K] {m : ℕ} (L : Submodule (𝓞 K) (Fin m → K))
    (hL : Submodule.span K (L : Set (Fin m → K)) = ⊤) (W : Submodule K (Fin m → K)) :
    Submodule.span K ((L ⊓ W.restrictScalars (𝓞 K) : Submodule (𝓞 K) (Fin m → K)) : Set (Fin m → K)) = W := by sorry
