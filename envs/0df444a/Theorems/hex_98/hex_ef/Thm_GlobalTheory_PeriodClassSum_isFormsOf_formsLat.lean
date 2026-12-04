-- Prove2me | Theorems.hex_98.hex_ef.Thm_GlobalTheory_PeriodClassSum_isFormsOf_formsLat
-- name    : GlobalTheory.PeriodClassSum.isFormsOf_formsLat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:31:02.597623+00:00
-- url     : https://prove2.me/theorems/98ef035c-8e7e-5a11-942c-1783dbf40d1b
-- title:
--   Period Class Sum: is Forms Of forms Lat
-- statement:
--   The Period Class Sum construction uses the is Forms Of forms Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsClassSumPairingFormsLat.lean#L149-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsClassSumPairingFormsLat.lean#L149-L161

import Mathlib
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodClassSum
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke
open scoped Matrix ComplexOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok)

theorem GlobalTheory.PeriodClassSum.isFormsOf_formsLat (hG : ∀ v : InfinitePlace K, (S.gramV.map v.embedding).PosDef) (N : Submodule (𝓞 K) S.EqFun) :
    IsFormsOf S h N (formsLat S h N) (LinearEquiv.refl _ _) := by sorry
