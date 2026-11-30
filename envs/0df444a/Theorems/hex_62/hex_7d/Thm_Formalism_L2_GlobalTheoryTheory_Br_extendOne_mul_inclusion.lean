-- Prove2me | Theorems.hex_62.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_Br_extendOne_mul_inclusion
-- name    : Formalism.L2.GlobalTheoryTheory.Br.extendOne_mul_inclusion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:21:32.218149+00:00
-- url     : https://prove2.me/theorems/627df23d-fa75-41e7-b524-7c15903fc35c
-- title:
--   Br: extend One mul inclusion
-- statement:
--   The Br construction uses the extend One mul inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExtendOneMulVecSingleLast.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExtendOneMulVecSingleLast.lean#L18-L27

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

theorem Formalism.L2.GlobalTheoryTheory.Br.extendOne_mul_inclusion (g : Matrix (Fin n) (Fin n) R) : blk1 g * inclusionAlt = inclusionAlt * g := by sorry
