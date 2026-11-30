-- Prove2me | Theorems.hex_9c.hex_c4.Thm_P2M_GlobalTheory_StdLocZeta_toRows__mul_99c8505124f9
-- name    : P2M_GlobalTheory_StdLocZeta_toRows__mul_99c8505124f9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:22.569611+00:00
-- url     : https://prove2.me/theorems/9cc4808a-2423-5e9e-82cd-d69ec876ef77
-- title:
--   P2 M Global Theory Std Loc Zeta to Rows  mul 99c8505124f9: P2 M Global Theory Std Loc Zeta to Rows  mul 99c8505124f9
-- statement:
--   The P2 M Global Theory Std Loc Zeta to Rows  mul 99c8505124f9 construction uses the P2 M Global Theory Std Loc Zeta to Rows  mul 99c8505124f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerFactorEqOneOfExpAt.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerFactorEqOneOfExpAt.lean#L51-L52

import Mathlib
import Definitions.hex_e3.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VolumeFlatSection
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_00.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowBlockIndicatorFromLtIff
import Definitions.hex_1b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerFactorEqOneOfExpAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection
open scoped NNReal ENNReal
noncomputable section
attribute [local instance 2000] GlobalTheory.SplitWeil.matrixMeasurableSpace
open GlobalTheory GlobalTheory.StdLocZeta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n n' : ℕ}

theorem P2M_GlobalTheory_StdLocZeta_toRows__mul_99c8505124f9 {m : Type} [Fintype m] (x : Matrix (Fin n ⊕ Fin n') m k) (g : Matrix m (Fin n) k) :
    (x * g).toRows₁ = x.toRows₁ * g := by sorry

alias «GlobalTheory».«StdLocZeta».«toRows₁_mul» := P2M_GlobalTheory_StdLocZeta_toRows__mul_99c8505124f9
