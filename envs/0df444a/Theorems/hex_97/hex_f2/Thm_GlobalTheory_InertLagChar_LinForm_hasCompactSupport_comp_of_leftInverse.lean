-- Prove2me | Theorems.hex_97.hex_f2.Thm_GlobalTheory_InertLagChar_LinForm_hasCompactSupport_comp_of_leftInverse
-- name    : GlobalTheory.InertLagChar.LinForm.hasCompactSupport_comp_of_leftInverse
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T21:02:42.941569+00:00
-- url     : https://prove2.me/theorems/97f22963-b310-56bb-a09e-64de00090e62
-- title:
--   Lin Form: has Compact Support comp of left Inverse
-- statement:
--   The Lin Form construction uses the has Compact Support comp of left Inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianDiagonalIntegralExtendsLinearForm.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianDiagonalIntegralExtendsLinearForm.lean#L10-L16

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_15.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDiagonalIntegralExtendsLinearForm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertVacLag GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.InertLagChar GlobalTheory.InertLagChar.LinForm

theorem GlobalTheory.InertLagChar.LinForm.hasCompactSupport_comp_of_leftInverse {X Y M : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [Zero M] {f : X → Y} {l : Y → X} (hl : Continuous l) (hlf : ∀ x, l (f x) = x) {g : Y → M}
    (hg : HasCompactSupport g) : HasCompactSupport (g ∘ f) := by sorry
