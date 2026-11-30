-- Prove2me | Theorems.hex_aa.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_forms_finite_dimensional
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_forms_finite_dimensional
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:49:08.650587+00:00
-- url     : https://prove2.me/theorems/aa9095b8-1a91-5748-8ba6-2cef3dfb264a
-- title:
--   Local Lattice Bases: ramified forms finite dimensional
-- statement:
--   The Local Lattice Bases construction uses the ramified forms finite dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiamondPreservesRationalFormZero.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiamondPreservesRationalFormZero.lean#L87-L89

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_forms_finite_dimensional (i : ℕ) : FiniteDimensional ℂ (MramI D u i) := by sorry
