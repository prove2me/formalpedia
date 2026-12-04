-- Prove2me | Theorems.hex_c0.hex_3b.Thm_GlobalTheory_DetSelfDual_star_mem_one
-- name    : GlobalTheory.DetSelfDual.star_mem_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:52.787152+00:00
-- url     : https://prove2.me/theorems/c03b1a56-6d00-50dd-9112-8a787c91edf6
-- title:
--   Det Self Dual: star mem one
-- statement:
--   The Det Self Dual construction uses the star mem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L13-L15

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
import Theorems.hex_85.hex_29.Thm_Formalism_L2_DIV_CSD_star_mem_one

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

theorem GlobalTheory.DetSelfDual.star_mem_one {a : E} (ha : a ∈ (1 : Submodule (𝓞 E) E)) : star a ∈ (1 : Submodule (𝓞 E) E) := by sorry
