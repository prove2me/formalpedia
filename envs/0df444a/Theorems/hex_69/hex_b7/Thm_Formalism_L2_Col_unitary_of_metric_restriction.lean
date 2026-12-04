-- Prove2me | Theorems.hex_69.hex_b7.Thm_Formalism_L2_Col_unitary_of_metric_restriction
-- name    : Formalism.L2.Col.unitary_of_metric_restriction
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:58:20.531383+00:00
-- url     : https://prove2.me/theorems/69b7adff-87c1-59a0-924a-d514f90cada1
-- title:
--   Col: unitary of metric restriction
-- statement:
--   The Col construction uses the unitary of metric restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ToHLatLemmas.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ToHLatLemmas.lean#L40-L51

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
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
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V] {n : ℕ}

theorem Formalism.L2.Col.unitary_of_metric_restriction {n d : ℕ} (Xv : Matrix (Fin n) (Fin n) ℂ) (E : Matrix (Fin n) (Fin d) ℂ)
    (Y : Matrix (Fin d) (Fin d) ℂ) (hY : IsUnit Y.det) (h : metOf Y = restrMetC E (metOf Xv)) :
    (Xv⁻¹ * E * Y)ᴴ * (Xv⁻¹ * E * Y) = 1 := by sorry
