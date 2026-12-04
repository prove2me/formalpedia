-- Prove2me | Theorems.hex_a1.hex_a0.Thm_GlobalTheory_DetSelfDual_star_det_mul_det_mem
-- name    : GlobalTheory.DetSelfDual.star_det_mul_det_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:06:42.896752+00:00
-- url     : https://prove2.me/theorems/a1a0196c-fb06-5e3e-8c32-8cdc7e43608f
-- title:
--   Det Self Dual: star det mul det mem
-- statement:
--   The Det Self Dual construction uses the star det mul det mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L47-L54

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

theorem GlobalTheory.DetSelfDual.star_det_mul_det_mem {N : Submodule (𝓞 E) (Sp E n)} (hN : dual (hStd E n) N = N)
    {A B : Matrix (Fin n) (Fin n) E} (hA : ∀ j, A.col j ∈ N) (hB : ∀ j, B.col j ∈ N) :
    star A.det * B.det ∈ (1 : Submodule (𝓞 E) E) := by sorry
