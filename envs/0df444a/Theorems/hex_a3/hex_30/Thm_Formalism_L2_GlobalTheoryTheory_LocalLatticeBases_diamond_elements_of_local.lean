-- Prove2me | Theorems.hex_a3.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_elements_of_local
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.diamond_elements_of_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:19:45.746282+00:00
-- url     : https://prove2.me/theorems/a330e89d-544e-4220-8915-c0d24aaf7e2c
-- title:
--   Local Lattice Bases: diamond elements of local
-- statement:
--   The Local Lattice Bases construction uses the diamond elements of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L263-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L263-L266

import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
import Definitions.hex_eb.hex_bb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ComplementSmulLocalExtensionMatrix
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
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
open Formalism.BasicNotions Formalism.L2.Forms
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.diamond_elements_of_local (Tf : FormsTied D u) (h : LocalDiamondElementsExist Tf) : DiamondElementsExist Tf := by sorry
