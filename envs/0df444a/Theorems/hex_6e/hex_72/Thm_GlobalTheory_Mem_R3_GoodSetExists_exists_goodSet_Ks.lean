-- Prove2me | Theorems.hex_6e.hex_72.Thm_GlobalTheory_Mem_R3_GoodSetExists_exists_goodSet_Ks
-- name    : GlobalTheory.Mem.R3.GoodSetExists.exists_goodSet_Ks
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:02:40.945935+00:00
-- url     : https://prove2.me/theorems/6e72fe88-660b-5a16-8ab0-1fe1b4914f0e
-- title:
--   Good Set Exists: exists good Set Ks
-- statement:
--   The Good Set Exists construction uses the exists good Set Ks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGoodCharacterSetIdempotentCoeffCoefficient.lean#L45-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGoodCharacterSetIdempotentCoeffCoefficient.lean#L45-L105

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemLevelOfLocalDepth
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCardCodeWordStagesFiniteGroupEq
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_5f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIrrCharOneMulIrrCharColumnOrthogonalityStatement
import Definitions.hex_fc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassFunctionActsByScalarOnIrrCharStatement
import Definitions.hex_50.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralIdempotentEqSumCharacterIdempotentsStatement
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharCompMemComplexIrrCharSetStatement
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharRealiseOfPrimitiveRootCardStatement
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharMemClosurePrimitiveRootCardStatement
import Definitions.hex_51.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodCharacterSetIdempotentCoeffCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.GoodSetExists
variable (X : Stages) (px : PreX X.B.toPre)

theorem GlobalTheory.Mem.R3.GoodSetExists.exists_goodSet_Ks (eR : Gc X.B px ≃* G0g X.toD7.nd) :
    ∃ Xg : Finset (Gc X.B px → X.B.LL), GoodSet X (px := px) eR Xg ∧ ∀ g, (idemOf Xg).coeff g ∈ X.B.Ks := by sorry
