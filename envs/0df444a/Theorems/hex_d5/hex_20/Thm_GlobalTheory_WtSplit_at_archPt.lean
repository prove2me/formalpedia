-- Prove2me | Theorems.hex_d5.hex_20.Thm_GlobalTheory_WtSplit_at_archPt
-- name    : GlobalTheory.WtSplit.at_archPt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:00:35.20842+00:00
-- url     : https://prove2.me/theorems/d520ef39-db0a-5d3f-ba03-a28c2d95c148
-- title:
--   Wt Split: at arch Pt
-- statement:
--   The Wt Split construction uses the at arch Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaUnramified.lean#L111-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaUnramified.lean#L111-L119

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwarStatement
import Definitions.hex_78.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeSpaceFiniteDimensionalStatement
import Definitions.hex_5c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionFockDegreeFormulaStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeLeSpanInvariantVectorsStatement
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMulOfAdaptedPlaneStatement
import Definitions.hex_26.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.WtSplit
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.WtSplit.at_archPt (t : κ → mixedEmbedding.mixedSpace F) : At (evI F) (archPt t) := by sorry
