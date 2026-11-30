-- Prove2me | Theorems.hex_65.hex_95.Thm_GlobalTheory_LocDual_mulVec_mem_of_span
-- name    : GlobalTheory.LocDual.mulVec_mem_of_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:32:36.472209+00:00
-- url     : https://prove2.me/theorems/6595df85-0e01-5beb-a083-62cf353a65d3
-- title:
--   Loc Dual: mul Vec mem of span
-- statement:
--   The Loc Dual construction uses the mul Vec mem of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualHermitianFlagAtComplexEmbedding.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualHermitianFlagAtComplexEmbedding.lean#L35-L42

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_e3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpSetBaseChange
import Definitions.hex_45.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MainTheorem
import Definitions.hex_dc.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagAtComplexEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.LocDual
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
omit [NumberField E]

theorem GlobalTheory.LocDual.mulVec_mem_of_span (φ : E →+* ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) (S : Set (Fin n → E))
    (W : Submodule ℂ (Fin n → ℂ)) (h : ∀ y ∈ S, (Q *ᵥ fun l => φ (y l)) ∈ W) {u : Fin n → ℂ}
    (hu : u ∈ Submodule.span ℂ ((fun w : Fin n → E => fun i => φ (w i)) '' S)) : Q *ᵥ u ∈ W := by sorry
