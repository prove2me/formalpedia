-- Prove2me | Theorems.hex_59.hex_54.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_val_integral_nonneg
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_val_integral_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:41:23.333157+00:00
-- url     : https://prove2.me/theorems/5954eaeb-ae3b-59a6-a39f-2513cb37b156
-- title:
--   Local Lattice Bases: bw A val integral nonneg
-- statement:
--   The Local Lattice Bases construction uses the bw A val integral nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L77-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L77-L109

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) (w : Pl.Pl)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_val_integral_nonneg (x : LL) (hx : IsIntegral ℤ x) : (0 : WithTop ℤ) ≤ Pl.val w x := by sorry
