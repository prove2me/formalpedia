-- Prove2me | Theorems.hex_58.hex_04.Thm_GlobalTheory_OneMapRef_RealMove_finPart_cA
-- name    : GlobalTheory.OneMapRef.RealMove.finPart_cA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:07:02.608872+00:00
-- url     : https://prove2.me/theorems/580417c4-8f93-528b-94fa-0bf14ef79c81
-- title:
--   Real Move: fin Part c A
-- statement:
--   The Real Move construction uses the fin Part c A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIdeleAt.lean#L144-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIdeleAt.lean#L144-L151

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqNegOfCommute
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_f4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdeleAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.RealMove
variable {D : D7}

theorem GlobalTheory.OneMapRef.RealMove.finPart_cA (z : AE D) (hz : finPart D z = 1) : finPart D (cA D z) = 1 := by sorry
