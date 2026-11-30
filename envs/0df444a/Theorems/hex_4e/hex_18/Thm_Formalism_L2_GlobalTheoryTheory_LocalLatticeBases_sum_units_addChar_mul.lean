-- Prove2me | Theorems.hex_4e.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_sum_units_addChar_mul
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.sum_units_addChar_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:24:02.337306+00:00
-- url     : https://prove2.me/theorems/4e18140f-7fe3-5083-a1e2-787fb5b8b107
-- title:
--   Local Lattice Bases: sum units add Char mul
-- statement:
--   The Local Lattice Bases construction uses the sum units add Char mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusIdentitiesNoKernelOfClauses.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusIdentitiesNoKernelOfClauses.lean#L9-L25

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.sum_units_addChar_mul {k : Type} [Field k] [Fintype k] [DecidableEq k] (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (c : k) (hc : c ≠ 0) : ∑ b : kˣ, ψ (c * (b : k)) = -1 := by sorry
