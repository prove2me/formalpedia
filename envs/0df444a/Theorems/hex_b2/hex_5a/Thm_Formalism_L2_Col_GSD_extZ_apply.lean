-- Prove2me | Theorems.hex_b2.hex_5a.Thm_Formalism_L2_Col_GSD_extZ_apply
-- name    : Formalism.L2.Col.GSD.extZ_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:14:14.592878+00:00
-- url     : https://prove2.me/theorems/b25abe46-f7bd-591f-8b82-b2b017781612
-- title:
--   GSD: ext Z apply
-- statement:
--   The GSD construction uses the ext Z apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L128-L133

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok) (hf : S.Free)
open Classical

theorem Formalism.L2.Col.GSD.extZ_apply (c c' : S.Cl) (x : S.V) :
    ((S.extZ h hf c x : S.EqFun) : S.D → S.V) (S.outSec.rep c') = if c' = c then x else 0 := by sorry
