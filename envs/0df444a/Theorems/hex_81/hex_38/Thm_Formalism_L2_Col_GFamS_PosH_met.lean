-- Prove2me | Theorems.hex_81.hex_38.Thm_Formalism_L2_Col_GFamS_PosH_met
-- name    : Formalism.L2.Col.GFamS.PosH.met
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:17.102318+00:00
-- url     : https://prove2.me/theorems/813864f4-669b-51da-b14c-a31fa6f063fb
-- title:
--   Pos H: met
-- statement:
--   The Pos H construction uses the met property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L136-L137

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_dd.hex_62.Thm_Formalism_L2_Col_GSD_PosH_met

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
variable {F}

theorem Formalism.L2.Col.GFamS.PosH.met {h : F.Ok} (hp : F.PosH h) (v : InfinitePlace K) :
    metOf (stdFrame (F.hGram h) v) = (F.hGram h).map v.embedding := by sorry
