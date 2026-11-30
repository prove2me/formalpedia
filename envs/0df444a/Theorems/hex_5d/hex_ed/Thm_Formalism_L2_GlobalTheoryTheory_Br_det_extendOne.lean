-- Prove2me | Theorems.hex_5d.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_Br_det_extendOne
-- name    : Formalism.L2.GlobalTheoryTheory.Br.det_extendOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:21:31.6662+00:00
-- url     : https://prove2.me/theorems/5ded977a-cbc5-40d1-aa2a-4cc0123ce7e5
-- title:
--   Br: det extend One
-- statement:
--   The Br construction uses the det extend One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExtendOneMulVecSingleLast.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExtendOneMulVecSingleLast.lean#L36-L37

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.det_extendOne (g : Matrix (Fin n) (Fin n) R) : (blk1 g).det = g.det := by sorry
