-- Prove2me | Theorems.hex_c6.hex_d9.Thm_Formalism_L2_Indef_IndefRows_dZ_eq
-- name    : Formalism.L2.Indef.IndefRows.dZ_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:48:30.801864+00:00
-- url     : https://prove2.me/theorems/c6d9ccb3-9815-4714-8b6a-e0ea4fcda621
-- title:
--   Indef Rows: d Z eq
-- statement:
--   The Indef Rows construction uses the d Z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefUse.lean#L111-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefUse.lean#L111-L111

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_bc.hex_5b.Def_Formalism_JacquetSubsetSums_SeparationTR
import Definitions.hex_5d.hex_c4.Def_Formalism_DivisorInequality_StatementObj
import Definitions.hex_39.hex_1b.Def_Formalism_QuotientMetricDivisors_DivIntoDualShift
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Indef.IndefRows
variable {Bs : DefBase K} {Df : DefSide Bs} (S : IndefRows Df)
include S

theorem Formalism.L2.Indef.IndefRows.dZ_eq (j : Bs.J) (t : Bs.Tup) : Df.dZ j t = S.dW j := by sorry
