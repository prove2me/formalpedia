-- Prove2me | Theorems.hex_d2.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_U_op_preserves_forms_level_zero
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.U_op_preserves_forms_level_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:54.919044+00:00
-- url     : https://prove2.me/theorems/d21c91f0-ded6-532a-bb83-185646917c0b
-- title:
--   Local Lattice Bases: U op preserves forms level zero
-- statement:
--   The Local Lattice Bases construction uses the U op preserves forms level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdelicFunctionExtendsFromClasses.lean#L120-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdelicFunctionExtendsFromClasses.lean#L120-L159

import Definitions.hex_85.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleStabilisersOfCompatibleForms
import Definitions.hex_f9.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PUpNat
import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionExtendsFromClasses
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.U_op_preserves_forms_level_zero (Tf : FormsTied D u) (v : (D.mem u).A.vT) (φ : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ)
    (hφ : φ ∈ (D.fm u).Fi 0) : Formalism.MainNotions.product_first_zeroth_parts.Uop D u 0 v φ ∈ (D.fm u).Fi 0 := by sorry
