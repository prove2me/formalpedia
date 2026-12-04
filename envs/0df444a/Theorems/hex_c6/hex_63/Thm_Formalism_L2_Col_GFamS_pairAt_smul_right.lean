-- Prove2me | Theorems.hex_c6.hex_63.Thm_Formalism_L2_Col_GFamS_pairAt_smul_right
-- name    : Formalism.L2.Col.GFamS.pairAt_smul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:19:05.018183+00:00
-- url     : https://prove2.me/theorems/c6632087-3702-574b-b3c1-17b144c25e1c
-- title:
--   GFam S: pair At smul right
-- statement:
--   The GFam S construction uses the pair At smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L187-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L187-L191

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_19.hex_8c.Thm_Formalism_L2_Col_GSD_pairAt_smul_right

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
variable (F)
variable {F}
variable (F)

theorem Formalism.L2.Col.GFamS.pairAt_smul_right (v : InfinitePlace K) (a : K) (x y : F.V) :
    F.pairAt v x (a • y) = v.embedding a * F.pairAt v x y := by sorry
