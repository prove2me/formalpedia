-- Prove2me | Theorems.hex_6e.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_two_le_rank_of_level
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.two_le_rank_of_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:27:56.860907+00:00
-- url     : https://prove2.me/theorems/6ebea51d-c082-5234-ae34-7f25409897de
-- title:
--   Local Lattice Bases: two le rank of level
-- statement:
--   The Local Lattice Bases construction uses the two le rank of level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiamondPreservesRationalFormZero.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiamondPreservesRationalFormZero.lean#L91-L92

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Classical
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.two_le_rank_of_level (i : ℕ) : 2 ≤ D.R.N i := by sorry
