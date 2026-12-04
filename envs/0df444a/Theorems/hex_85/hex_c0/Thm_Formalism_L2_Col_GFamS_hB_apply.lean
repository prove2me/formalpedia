-- Prove2me | Theorems.hex_85.hex_c0.Thm_Formalism_L2_Col_GFamS_hB_apply
-- name    : Formalism.L2.Col.GFamS.hB_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:30.116829+00:00
-- url     : https://prove2.me/theorems/85c02ec9-2aab-5a08-a290-85c6d203cf1a
-- title:
--   GFam S: h B apply
-- statement:
--   The GFam S construction uses the h B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L115-L116

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_59.hex_95.Thm_Formalism_L2_Col_GSD_hB_apply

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

theorem Formalism.L2.Col.GFamS.hB_apply (h : F.Ok) (i : Fin (F.hDim h)) : F.res h (F.hB h i) = (F.toCSD h).basis i := by sorry
