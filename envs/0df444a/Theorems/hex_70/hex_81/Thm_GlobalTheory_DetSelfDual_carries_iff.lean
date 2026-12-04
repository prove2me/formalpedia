-- Prove2me | Theorems.hex_70.hex_81.Thm_GlobalTheory_DetSelfDual_carries_iff
-- name    : GlobalTheory.DetSelfDual.carries_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:06:30.138041+00:00
-- url     : https://prove2.me/theorems/7081aefc-0d35-524b-8ebe-2af4fc79c453
-- title:
--   Det Self Dual: carries iff
-- statement:
--   The Det Self Dual construction uses the carries iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L17-L31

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

theorem GlobalTheory.DetSelfDual.carries_iff (N : Submodule (𝓞 E) (Sp E n)) (A : Matrix (Fin n) (Fin n) E) :
    (∀ v ∈ stdLat E n, A.mulVec v ∈ N) ↔ ∀ j, A.col j ∈ N := by sorry
