-- Prove2me | Theorems.hex_b1.hex_28.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_slope_formula_of_isometry
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.slope_formula_of_isometry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:57:49.064533+00:00
-- url     : https://prove2.me/theorems/b1284296-9d1c-5abe-b2f9-bffab9cc17a9
-- title:
--   Local Lattice Bases: slope formula of isometry
-- statement:
--   The Local Lattice Bases construction uses the slope formula of isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/SlopeFormulaOfCharacterFinite.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/SlopeFormulaOfCharacterFinite.lean#L12-L14

import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_MetricDisjointSupportOrthogonal
import Definitions.hex_dd.hex_00.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PolynomialFunctionFrameTranslate
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_59.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeFormulaOfCharacterFinite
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
open Formalism.BasicNotions Formalism.L2.Forms

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.slope_formula_of_isometry {D : D7} {u : D.what₂.Word} (hS : Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u) (Tf : FormsTied D u)
    (hA : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (hI : DiamondIsometry D u) : RamifiedSlopeFormula D u := by sorry
