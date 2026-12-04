-- Prove2me | Theorems.hex_c9.hex_e9.Thm_GlobalTheory_DetSelfDual_exists_denom
-- name    : GlobalTheory.DetSelfDual.exists_denom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:03:16.254572+00:00
-- url     : https://prove2.me/theorems/c9e9d8cb-9a8f-58f5-b8e4-c6cc3c4a48dc
-- title:
--   Det Self Dual: exists denom
-- statement:
--   The Det Self Dual construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L95-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L95-L107

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetSelfDual
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
omit [StarRing E]

theorem GlobalTheory.DetSelfDual.exists_denom (P : HeightOneSpectrum (𝓞 E)) (F : Finset E) (h : ∀ x ∈ F, P.valuation E x ≤ 1) :
    ∃ t : 𝓞 E, t ∉ P.asIdeal ∧ ∀ x ∈ F, t • x ∈ (1 : Submodule (𝓞 E) E) := by sorry
