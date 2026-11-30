-- Prove2me | Theorems.hex_90.hex_7b.Thm_GlobalTheory_FinGL_MackeyCosets_eval_dc
-- name    : GlobalTheory.FinGL.MackeyCosets.eval_dc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:04.925292+00:00
-- url     : https://prove2.me/theorems/907be4d8-027d-57b0-9793-3897a3dc0a22
-- title:
--   Mackey Cosets: eval dc
-- statement:
--   The Mackey Cosets construction uses the eval dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenCoindMackeyDoubleCosets.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenCoindMackeyDoubleCosets.lean#L33-L35

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_09.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenCoindMackeyDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.MackeyCosets
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G : Type} [Group G] {P U : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ P V) (χ : G → ℂ)

theorem GlobalTheory.FinGL.MackeyCosets.eval_dc (φ : eig (Representation.coind P.subtype σ) (U : Set G) χ) (y p u : G) (hp : p ∈ P) (hu : u ∈ U) :
    φ.1.1 (p * y * u) = χ u • σ ⟨p, hp⟩ (φ.1.1 y) := by sorry
