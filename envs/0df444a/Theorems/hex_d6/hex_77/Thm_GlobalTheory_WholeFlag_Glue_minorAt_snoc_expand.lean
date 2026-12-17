-- Prove2me | Theorems.hex_d6.hex_77.Thm_GlobalTheory_WholeFlag_Glue_minorAt_snoc_expand
-- name    : GlobalTheory.WholeFlag.Glue.minorAt_snoc_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:24:02.865288+00:00
-- url     : https://prove2.me/theorems/d677ff74-e1cf-5c58-95bf-91b44a0a5e1d
-- title:
--   Glue: minor At snoc expand
-- statement:
--   The Glue construction uses the minor At snoc expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L22-L33

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
variable {K : Type} [Field K] {g : ℕ}

theorem GlobalTheory.WholeFlag.Glue.minorAt_snoc_expand (H : Matrix (Fin (g + g)) (Fin g) K) (σ : ∀ k : ℕ, Fin k → Fin (g + g)) (k : Fin g)
    (r : Fin (g + g)) :
    minorAt H ((k : ℕ) + 1) k.2 (Fin.snoc (σ k) r) = ∑ j : Fin ((k : ℕ) + 1),
      (-1) ^ ((k : ℕ) + (j : ℕ)) * H r (Fin.castLE k.2 j) *
        (Matrix.of fun a b : Fin k => H (σ k a) (Fin.castLE k.2 (j.succAbove b))).det := by sorry
