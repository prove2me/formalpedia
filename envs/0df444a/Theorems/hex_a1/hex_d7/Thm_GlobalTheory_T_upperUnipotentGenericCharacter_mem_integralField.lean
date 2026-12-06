-- Prove2me | Theorems.hex_a1.hex_d7.Thm_GlobalTheory_T_upperUnipotentGenericCharacter_mem_integralField
-- name    : GlobalTheory.T.upperUnipotentGenericCharacter_mem_integralField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:39:27.428194+00:00
-- url     : https://prove2.me/theorems/a1d7d616-e431-51c4-8ab1-45f924feaad2
-- title:
--   T: upper Unipotent Generic Character mem integral Field
-- statement:
--   The T construction uses the upper Unipotent Generic Character mem integral Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpperUnipotentGenericCharacterMemIntegralFieldStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpperUnipotentGenericCharacterMemIntegralFieldStatement.lean#L9-L10

import Mathlib
import Definitions.hex_33.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperUnipotentGenericCharacterMemIntegralField
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_22.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperUnipotentGenericCharacterMemIntegralFieldStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.upperUnipotentGenericCharacter_mem_integralField : ∀ (B : Base) (px : PreX B.toPre) (I : Col2.ColIn B px) (p : lev0 I), ((chr0 I p : B.LLˣ) : B.LL) ∈ B.Ks := by sorry
