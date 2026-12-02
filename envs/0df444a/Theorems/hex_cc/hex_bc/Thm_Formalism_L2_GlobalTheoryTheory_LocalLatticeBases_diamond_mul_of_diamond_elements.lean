-- Prove2me | Theorems.hex_cc.hex_bc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_mul_of_diamond_elements
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.diamond_mul_of_diamond_elements
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:50:03.338632+00:00
-- url     : https://prove2.me/theorems/ccbc4f9d-3da0-52f7-ad8c-79409da80e80
-- title:
--   Local Lattice Bases: diamond mul of diamond elements
-- statement:
--   The Local Lattice Bases construction uses the diamond mul of diamond elements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdelicFunctionRightTranslateDiamond.lean#L215-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdelicFunctionRightTranslateDiamond.lean#L215-L216

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.diamond_mul_of_diamond_elements (Tf : FormsTied D u) (hE : DiamondElementsExist Tf) : Formalism.MainNotions.product_first_zeroth_parts.DiaMul D u := by sorry
