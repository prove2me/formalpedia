-- Prove2me | Theorems.hex_5e.hex_65.Thm_Formalism_L2_Col_GFamS_subMat_injective
-- name    : Formalism.L2.Col.GFamS.subMat_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:48:53.437591+00:00
-- url     : https://prove2.me/theorems/5e65a1f2-cd35-5c90-ad87-47d6f32418b9
-- title:
--   GFam S: sub Mat injective
-- statement:
--   The GFam S construction uses the sub Mat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L128-L129

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_89.hex_53.Thm_Formalism_L2_Col_GFam_subMat_injective
import Theorems.hex_f5.hex_b0.Thm_Formalism_L2_Col_GSD_subMat_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)

theorem Formalism.L2.Col.GFamS.subMat_injective (h : F.Ok) (U : Submodule K F.Forms) : Function.Injective (F.subMat h U).mulVec := by sorry
