-- Prove2me | Theorems.hex_4d.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_mem_ramified_forms_iff
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.mem_ramified_forms_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:56:41.883102+00:00
-- url     : https://prove2.me/theorems/4d7d6cd5-438b-4ff6-a9a8-df41f4f007e4
-- title:
--   Local Lattice Bases: mem ramified forms iff
-- statement:
--   The Local Lattice Bases construction uses the mem ramified forms iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiamondPreservesRationalFormZero.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiamondPreservesRationalFormZero.lean#L64-L67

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.mem_ramified_forms_iff {i : ℕ} (φ : Fn D u i) :
    φ ∈ MramI D u i ↔ φ ∈ (D.fm u).Fi i ∧ ∀ v, Nm D u i v φ = 0 := by sorry
