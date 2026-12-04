-- Prove2me | Theorems.hex_55.hex_a4.Thm_Formalism_L2_Col_GFamS_subB_equivFun
-- name    : Formalism.L2.Col.GFamS.subB_equivFun
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:48:57.222879+00:00
-- url     : https://prove2.me/theorems/55a43105-d7ce-5bef-8373-07ce301ffadf
-- title:
--   GFam S: sub B equiv Fun
-- statement:
--   The GFam S construction uses the sub B equiv Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L118-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L118-L126

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_c5.hex_9c.Thm_Formalism_L2_Col_GFam_subB_equivFun
import Theorems.hex_60.hex_99.Thm_Formalism_L2_Col_GSD_subB_equivFun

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

theorem Formalism.L2.Col.GFamS.subB_equivFun (h : F.Ok) (U : Submodule K F.Forms) (x : U) :
    (F.subMat h U).mulVec ((F.subB h U).equivFun x) = F.hCoord h (x : F.Forms) := by sorry
