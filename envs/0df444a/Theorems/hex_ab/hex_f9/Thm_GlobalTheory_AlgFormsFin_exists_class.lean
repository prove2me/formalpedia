-- Prove2me | Theorems.hex_ab.hex_f9.Thm_GlobalTheory_AlgFormsFin_exists_class
-- name    : GlobalTheory.AlgFormsFin.exists_class
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:58:28.50902+00:00
-- url     : https://prove2.me/theorems/abf9a0e5-d018-4b49-af37-85d07a9a2106
-- title:
--   Alg Forms Fin: exists class
-- statement:
--   The Alg Forms Fin construction uses the exists class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDimensionalForms.lean#L37-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDimensionalForms.lean#L37-L65

import Mathlib
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AlgFormsFin
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation3 "L⁺" => NumberField.maximalRealSubfield L

theorem GlobalTheory.AlgFormsFin.exists_class {N : ℕ} (hN : 0 < N) : ∃ (Q : Type) (_ : Finite Q) (c : ReciprocityTheory.Aut.AL L → Q),
    ∀ x ∈ ReciprocityTheory.Aut.ALint L, ∀ y ∈ ReciprocityTheory.Aut.ALint L, c x = c y →
      ∃ r ∈ ReciprocityTheory.Aut.ALint L, x - y = (N : ReciprocityTheory.Aut.AL L) * r := by sorry
