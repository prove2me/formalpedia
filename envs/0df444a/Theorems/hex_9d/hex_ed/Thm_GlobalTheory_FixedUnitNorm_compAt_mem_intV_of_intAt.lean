-- Prove2me | Theorems.hex_9d.hex_ed.Thm_GlobalTheory_FixedUnitNorm_compAt_mem_intV_of_intAt
-- name    : GlobalTheory.FixedUnitNorm.compAt_mem_intV_of_intAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:13:51.111809+00:00
-- url     : https://prove2.me/theorems/9ded43d6-8124-597a-b7a8-f25df23c48d4
-- title:
--   Fixed Unit Norm: comp At mem int V of int At
-- statement:
--   The Fixed Unit Norm construction uses the comp At mem int V of int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdeleComponentAtFinitePlaceIntegralMemLocalTenso.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdeleComponentAtFinitePlaceIntegralMemLocalTenso.lean#L8-L20

import Mathlib
import Definitions.hex_e3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SigV
import Definitions.hex_15.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdeleComponentAtFinitePlaceIntegralMemLocalTenso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl IsDedekindDomain NumberField GlobalTheory.FixedUnitNorm
open scoped TensorProduct
open GlobalTheory GlobalTheory.FixedUnitNorm

theorem GlobalTheory.FixedUnitNorm.compAt_mem_intV_of_intAt : ∀ (D : D7) (v : Pl D) (a : AE D), a ∈ intAt D (· = v) → compAt D v a ∈ intV D v := by sorry
