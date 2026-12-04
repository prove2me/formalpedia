-- Prove2me | Theorems.hex_b9.hex_53.Thm_GlobalTheory_LagrFormLine_isLocallyConstant_char
-- name    : GlobalTheory.LagrFormLine.isLocallyConstant_char
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:52.938204+00:00
-- url     : https://prove2.me/theorems/b953a5f4-bfa4-531d-9e82-5b095295c30c
-- title:
--   Lagr Form Line: is Locally Constant char
-- statement:
--   The Lagr Form Line construction uses the is Locally Constant char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagCoIsotropic.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagCoIsotropic.lean#L30-L43

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFormsProportionalFinitePlace
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.LinPair
noncomputable section
open GlobalTheory GlobalTheory.LagrFormLine
open MeasureTheory ValuativeRel

theorem GlobalTheory.LagrFormLine.isLocallyConstant_char (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ψ : AddChar k ℂ) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) : IsLocallyConstant (ψ : k → ℂ) := by sorry
