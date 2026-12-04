-- Prove2me | Theorems.hex_49.hex_e2.Thm_GlobalTheory_DetSelfDual_star_mul_mem
-- name    : GlobalTheory.DetSelfDual.star_mul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:46.064406+00:00
-- url     : https://prove2.me/theorems/49e28afb-050f-51c9-b560-b1a5c255c294
-- title:
--   Det Self Dual: star mul mem
-- statement:
--   The Det Self Dual construction uses the star mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L56-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L56-L73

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

theorem GlobalTheory.DetSelfDual.star_mul_mem {N : Submodule (𝓞 E) (Sp E n)} (hN : dual (hStd E n) N = N)
    {a b : E} (ha : a ∈ detLat N) (hb : b ∈ detLat N) : star a * b ∈ (1 : Submodule (𝓞 E) E) := by sorry
