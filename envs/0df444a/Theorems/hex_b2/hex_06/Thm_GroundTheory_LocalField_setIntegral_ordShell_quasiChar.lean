-- Prove2me | Theorems.hex_b2.hex_06.Thm_GroundTheory_LocalField_setIntegral_ordShell_quasiChar
-- name    : GroundTheory.LocalField.setIntegral_ordShell_quasiChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T09:43:13.844787+00:00
-- url     : https://prove2.me/theorems/b2066466-21ec-4891-b10a-97d8a2196506
-- title:
--   Local Field: set Integral ord Shell quasi Char
-- statement:
--   The Local Field construction uses the set Integral ord Shell quasi Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalZetaChar.lean#L162-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalZetaChar.lean#L162-L182

import Mathlib
import Definitions.hex_14.hex_8f.Def_GroundTheory_LocalFields_LocalZetaShell
import Definitions.hex_f5.hex_28.Def_GroundTheory_LocalFields_LocalZetaChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K] {χ : Kˣ →* ℂˣ}
open scoped Classical

theorem GroundTheory.LocalField.setIntegral_ordShell_quasiChar (hχ : Continuous χ) (k : ℤ) :
    ∫ u in ordShell K k, ((χ u : ℂˣ) : ℂ) ∂multHaar K =
      if IsUnramifiedChar χ then ((χ (unifUnit K) : ℂˣ) : ℂ) ^ k else 0 := by sorry
