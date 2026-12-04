-- Prove2me | Theorems.hex_af.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_withTop_zero_le_add_neg
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.withTop_zero_le_add_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:46:33.816356+00:00
-- url     : https://prove2.me/theorems/af903fbf-82a6-556f-b60b-0ce5cf81943d
-- title:
--   Local Lattice Bases: with Top zero le add neg
-- statement:
--   The Local Lattice Bases construction uses the with Top zero le add neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ValuationDetBasisChange.lean#L181-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ValuationDetBasisChange.lean#L181-L188

import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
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
open Formalism.BasicNotions NumberField Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.withTop_zero_le_add_neg (a : WithTop ℤ) (e : ℤ) (h : (e : WithTop ℤ) ≤ a) : 0 ≤ a + -(e : WithTop ℤ) := by sorry
