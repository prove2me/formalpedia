-- Prove2me | Theorems.hex_7b.hex_73.Thm_Formalism_L2_Pj_DatLin_blk_comp
-- name    : Formalism.L2.Pj.DatLin.blk_comp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:40:21.291228+00:00
-- url     : https://prove2.me/theorems/7b731b0a-80cd-4cdf-b0ab-93e68dfcc358
-- title:
--   Dat Lin: blk comp
-- statement:
--   The Dat Lin construction uses the blk comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DatMat.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DatMat.lean#L122-L126

import Mathlib
import Definitions.hex_16.hex_a1.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.DatLin
open Matrix Complex
variable {ι n : Type} [Fintype ι] [Fintype n]

theorem Formalism.L2.Pj.DatLin.blk_comp (N N' : ι → Matrix n n ℂ) : blk N ∘ₗ blk N' = blk (fun τ => N τ * N' τ) := by sorry
