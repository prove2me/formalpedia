-- Prove2me | Theorems.hex_80.hex_0f.Thm_GlobalTheory_IndLineGL_CellTorus_torusPt_central
-- name    : GlobalTheory.IndLineGL.CellTorus.torusPt_central
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:01:51.152514+00:00
-- url     : https://prove2.me/theorems/800fd431-951c-5ddd-a8bd-94079242c890
-- title:
--   Cell Torus: torus Pt central
-- statement:
--   The Cell Torus construction uses the torus Pt central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorTorusCharacter.lean#L94-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorTorusCharacter.lean#L94-L102

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCentralScalarDistinctGeometricLemmaCells
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.CellTorus
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m : ℕ} {b : Bool → Fin 3 → ℕ}

theorem GlobalTheory.IndLineGL.CellTorus.torusPt_central (t₁ t₂ : kˣ) (x : Levi k fun i : Fin 3 => Fin (blk3 m i)) :
    x * torusPt k m t₁ t₂ = torusPt k m t₁ t₂ * x := by sorry
